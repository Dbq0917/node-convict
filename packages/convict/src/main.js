/**
 * convict
 * Configuration management with support for environmental variables, files,
 * and validation.
 */
'use strict'

const fs = require('fs')
const parseArgs = require('yargs-parser')
const cloneDeep = require('lodash.clonedeep')

// Forbidden key paths, for protection against prototype pollution
const ALLOWED_OPTION_STRICT = 'strict'
const ALLOWED_OPTION_WARN = 'warn'

const VALIDATOR_KEYS = [
  'validate',
  'validator',
  'validators',
  'check',
  'checks',
  '$validate',
  'constraints',
  'invariants'
]

const VALUE_RULE_KEYS = [
  'lessThan', 'lt', 'lte', 'atMost', 'notGreaterThan', 'maxField',
  'capField', 'greaterThan', 'gt', 'gte', 'atLeast', 'notLessThan',
  'minField', 'floorField', 'min', 'max', 'minimum', 'maximum', 'range'
]

const DOMAIN_WRAPPER_KEYS = {
  domain: true,
  domains: true,
  service: true,
  services: true,
  site: true,
  sites: true,
  tenant: true,
  tenants: true
}

const LOWER_WORDS = [
  'minimum', 'min', 'floor', 'lower', 'low', 'start', 'from', 'bottom',
  'base', '起价', '底价', '下限', '最低'
]

const UPPER_WORDS = [
  'maximum', 'max', 'cap', 'ceiling', 'upper', 'high', 'end', 'to', 'top',
  '封顶', '顶价', '上限', '最高'
]

const BOUND_QUICK_RE = /min|max|floor|cap|lower|upper|start|from|bottom|base|minimum|maximum|ceiling|high|end|to|top|起价|底价|下限|最低|封顶|顶价|上限|最高/

let normalizedBoundWords = null

function assert(assertion, err_msg) {
  if (!assertion) {
    throw new Error(err_msg)
  }
}

// format can be a:
// - predefine type, as seen below
// - an array of enumerated values, e.g. ["production", "development", "testing"]
// - built-in JavaScript type, i.e. Object, Array, String, Number, Boolean, RegExp
// - or if omitted, the Object.prototype.toString.call of the default value

/**
 * Checks if x is a valid port
 *
 * @param {*} x
 * @returns {Boolean}
 */
function isPort(x) {
  return Number.isInteger(x) && x >= 0 && x <= 65535
}

/**
 * Checks if x is a windows named pipe
 *
 * @see https://msdn.microsoft.com/en-us/library/windows/desktop/aa365783(v=vs.85).aspx
 * @param {*} x
 * @returns {Boolean}
 */
function isWindowsNamedPipe(x) {
  return String(x).includes('\\\\.\\pipe\\')
}

const types = {
  '*': function() { },
  int: function(x) {
    assert(Number.isInteger(x), 'must be an integer')
  },
  nat: function(x) {
    assert(Number.isInteger(x) && x >= 0, 'must be a positive integer')
  },
  port: function(x) {
    assert(isPort(x), 'ports must be within range 0 - 65535')
  },
  windows_named_pipe: function(x) {
    assert(isWindowsNamedPipe(x), 'must be a valid pipe')
  },
  port_or_windows_named_pipe: function(x) {
    if (!isWindowsNamedPipe(x)) {
      assert(isPort(x), 'must be a windows named pipe or a number within range 0 - 65535')
    }
  }
}
// alias
types.integer = types.int

const custom_converters = new Map()

const parsers_registry = {'*': JSON.parse}

function isPlainObject(value) {
  return typeof value === 'object' && value !== null && !Array.isArray(value)
}

function asArray(value) {
  if (value === undefined || value === null) {
    return []
  }
  return Array.isArray(value) ? value : [value]
}

function getDomainFromPath(path) {
  const parts = path.split('.')
  if (parts.length > 2 && DOMAIN_WRAPPER_KEYS[parts[0]]) {
    return parts[1]
  }
  return parts[0]
}

function stableValueForHash(value) {
  if (value === null) {
    return 'null'
  }
  if (value === undefined) {
    return 'undefined'
  }
  if (typeof value === 'object') {
    try {
      return JSON.stringify(value)
    } catch (e) {
      return String(value)
    }
  }
  return String(value)
}

function sensitiveFingerprint(value) {
  // Loaded lazily so configuration startup does not pay the crypto module cost.
  // eslint-disable-next-line global-require
  const crypto = require('crypto')
  return crypto
    .createHash('sha256')
    .update(stableValueForHash(value))
    .digest('hex')
    .slice(0, 12)
}

function maskSensitiveValue(value) {
  return '[Sensitive:' + sensitiveFingerprint(value) + ']'
}

function normalizeConstraintName(name) {
  return String(name).toLowerCase().replace(/[^a-z0-9\u4e00-\u9fa5]/g, '')
}

function splitBoundName(name) {
  const normalized = normalizeConstraintName(name)
  if (!BOUND_QUICK_RE.test(normalized)) {
    return null
  }
  if (!normalizedBoundWords) {
    normalizedBoundWords = LOWER_WORDS.map(function(word) {
      return {word: normalizeConstraintName(word), side: 'lower'}
    }).concat(UPPER_WORDS.map(function(word) {
      return {word: normalizeConstraintName(word), side: 'upper'}
    }))
  }
  for (let i = 0; i < normalizedBoundWords.length; i++) {
    const entry = normalizedBoundWords[i]
    const index = normalized.indexOf(entry.word)
    if (index === -1) {
      continue
    }
    const before = normalized.slice(0, index)
    const after = normalized.slice(index + entry.word.length)
    return {
      side: entry.side,
      stem: before + after
    }
  }
  return null
}

function collectValidators(node) {
  const result = []
  if (!isPlainObject(node)) {
    return result
  }
  VALIDATOR_KEYS.forEach(function(key) {
    asArray(node[key]).forEach(function(validator) {
      if (typeof validator === 'function') {
        result.push(validator)
      }
    })
  })
  return result
}

function isNumericSchema(node) {
  if (!isPlainObject(node)) {
    return false
  }
  if (typeof node.default === 'number') {
    return true
  }
  return node.format === 'int' || node.format === 'integer' ||
    node.format === 'nat' || node.format === 'number' ||
    node.format === 'port' || node.format === 'port_or_windows_named_pipe' ||
    node.format === Number
}

function defineHidden(obj, key, value) {
  Object.defineProperty(obj, key, {
    value: value,
    writable: true,
    enumerable: false,
    configurable: true
  })
}

function isValidatorMetadataValue(value) {
  if (typeof value === 'function') {
    return true
  }
  if (Array.isArray(value)) {
    return value.length > 0 && value.every(function(item) {
      return typeof item === 'function'
    })
  }
  return false
}

function isSchemaMetadataKey(key, value) {
  if (VALIDATOR_KEYS.indexOf(key) !== -1 && isValidatorMetadataValue(value)) {
    return true
  }
  return (key === '$domain' || key === '_domain') && typeof value === 'string'
}

function flatten(obj, useProperties) {
  const stack = Object.keys(obj)
  let key

  const entries = []

  while (stack.length) {
    key = stack.shift()
    let val = walk(obj, key)
    if (typeof val === 'object' && !Array.isArray(val) && val != null) {
      if (useProperties) {
        if ('_cvtProperties' in val) {
          val = val._cvtProperties
          key = `${key}._cvtProperties`
        } else {
          entries.push([key, val])
          continue
        }
      }
      const subkeys = Object.keys(val)

      // Don't filter out empty objects
      if (subkeys.length > 0) {
        subkeys.forEach(function(subkey) {
          stack.push(`${key}.${subkey}`)
        })
        continue
      }
    }
    entries.push([key, val])
  }

  const flattened = {}
  entries.forEach(function(entry) {
    let key = entry[0]
    if (useProperties) {
      key = key.replace(/\._cvtProperties/g, '')
    }
    const val = entry[1]
    flattened[key] = val
  })

  return flattened
}

function makeSourceInfo(type, name, extra) {
  const info = {
    type: type,
    kind: type,
    origin: type,
    source: type,
    name: name === undefined ? null : name,
    sourceName: name === undefined ? null : name,
    label: type
  }
  if (name !== undefined && name !== null) {
    info.source = type + ':' + name
    info.label = info.source
  }
  if (extra && typeof extra === 'object') {
    Object.keys(extra).forEach(function(key) {
      info[key] = extra[key]
    })
  }
  return info
}

function normalizeSourceInfo(source, fallbackType) {
  if (!source) {
    return makeSourceInfo(fallbackType)
  }
  if (typeof source === 'object') {
    const type = source.type || source.kind || fallbackType || 'custom'
    const name = source.name !== undefined ? source.name :
      source.env !== undefined ? source.env :
        source.file !== undefined ? source.file :
          source.arg
    const info = makeSourceInfo(type, name)
    Object.keys(source).forEach(function(key) {
      info[key] = source[key]
    })
    if (!info.source) {
      info.source = source.label || type
    }
    return info
  }
  if (typeof source === 'string') {
    const separator = source.indexOf(':')
    if (separator > 0) {
      return makeSourceInfo(source.slice(0, separator), source.slice(separator + 1))
    }
    if (source === 'default' || source === 'set' || source === 'load' ||
        source === 'env' || source === 'argv' || source === 'file') {
      return makeSourceInfo(source)
    }
    return {
      type: 'custom',
      source: source,
      label: source,
      name: source
    }
  }
  return makeSourceInfo(fallbackType)
}

function getSourceInfo(config, path) {
  if (!config || !config._sources) {
    const fallback = makeSourceInfo('default')
    fallback.path = path
    fallback.field = path
    fallback.domain = getDomainFromPath(path || '')
    return fallback
  }
  if (Object.prototype.hasOwnProperty.call(config._sources, path)) {
    return config._sources[path]
  }
  if (schemaNodeFor(config, path)) {
    const fallback = makeSourceInfo('default')
    fallback.path = path
    fallback.field = path
    fallback.domain = getDomainFromPath(path || '')
    return fallback
  }
  let current = path
  while (current) {
    if (current !== path &&
        Object.prototype.hasOwnProperty.call(config._sources, current)) {
      return config._sources[current]
    }
    const index = current.lastIndexOf('.')
    if (index === -1) {
      break
    }
    current = current.slice(0, index)
  }
  const fallback = makeSourceInfo('default')
  fallback.path = path
  fallback.field = path
  fallback.domain = getDomainFromPath(path || '')
  return fallback
}

function schemaNodeFor(config, path) {
  if (!config || !config._schema) {
    return null
  }
  return traverseSchema(config._schema, path)
}

function recordSource(config, path, info, value, skipHistory, rawValue) {
  if (!config || !config._sources) {
    return info
  }
  config._sourceSequence = (config._sourceSequence || 0) + 1
  const node = schemaNodeFor(config, path)
  const sensitive = !!(node && node.sensitive)
  const entry = {
    type: info.type,
    source: info.source,
    name: info.name === undefined ? null : info.name,
    sequence: config._sourceSequence,
    path: path,
    sensitive: sensitive
  }
  if (!sensitive) {
    entry.value = value
    entry.rawValue = rawValue
  }
  const previousSource = config._sources[path]
  config._sources[path] = entry
  if (skipHistory || !previousSource || previousSource.type === 'default') {
    return entry
  }
  if (!config._sourceHistory[path]) {
    config._sourceHistory[path] = []
  }
  const history = config._sourceHistory[path]
  const previous = history[history.length - 1]
  if (!previous || previous.source !== entry.source ||
      previous.value !== entry.value) {
    history.push({
      type: entry.type,
      source: entry.source,
      name: entry.name,
      sequence: entry.sequence,
      value: entry.value
    })
    if (history.length > 8) {
      history.shift()
    }
  }
  return entry
}

function cloneSourceInfo(info) {
  if (!info) {
    return info
  }
  const clone = cloneDeep(info)
  if (!clone.kind) {
    clone.kind = clone.type
  }
  if (!clone.origin) {
    clone.origin = clone.type
  }
  if (!clone.label) {
    clone.label = clone.source
  }
  if (!clone.sourceName) {
    clone.sourceName = clone.name
  }
  if (!clone.path) {
    clone.path = clone.field
  }
  if (!clone.field) {
    clone.field = clone.path
  }
  if (!clone.domain) {
    clone.domain = getDomainFromPath(clone.field || '')
  }
  return clone
}

function attachErrorMeta(err, config, name, value, type) {
  const info = getSourceInfo(config, name)
  const parts = name.split('.')
  err.fullName = name
  err.field = name
  err.fieldName = parts[parts.length - 1]
  err.column = err.fieldName
  err.path = name
  err.fullPath = name
  err.fields = [name]
  err.domain = getDomainFromPath(name)
  err.source = info.source
  err.sourceType = info.type
  err.sourceName = info.name
  err.origin = info.type
  err.sourceInfo = info
  err.value = value
  err.validationType = type
  return err
}

function makeValidationContext(config, path, schemaItem, value) {
  const ctx = Object.create(schemaItem || null)
  const index = path.lastIndexOf('.')
  const parentPath = index === -1 ? '' : path.slice(0, index)
  const domain = getDomainFromPath(path)

  ctx.config = config
  ctx.path = path
  ctx.field = path
  ctx.domain = domain
  ctx.value = value
  ctx.get = function(childPath) {
    if (childPath === undefined || childPath === '') {
      return config.get(path)
    }
    const relative = parentPath ? parentPath + '.' + childPath : childPath
    if (schemaNodeFor(config, relative)) {
      return config.get(relative)
    }
    return config.get(childPath)
  }
  ctx.has = function(childPath) {
    const relative = parentPath ? parentPath + '.' + childPath : childPath
    if (schemaNodeFor(config, relative)) {
      return config.has(relative)
    }
    return config.has(childPath)
  }
  ctx.sibling = function(childPath) {
    return ctx.get(childPath)
  }
  ctx.source = function(childPath) {
    if (childPath === undefined || childPath === '') {
      return cloneSourceInfo(getSourceInfo(config, path))
    }
    const relative = parentPath ? parentPath + '.' + childPath : childPath
    const target = schemaNodeFor(config, relative) ? relative : childPath
    return cloneSourceInfo(getSourceInfo(config, target))
  }
  ctx.getSource = ctx.source
  ctx.sourceOf = ctx.source
  ctx.domainValue = function() {
    return config.get(domain)
  }
  ctx.toJSON = function() {
    return {
      domain: ctx.domain,
      field: ctx.field,
      value: ctx.value
    }
  }
  return ctx
}

function validate(instance, schema, strictValidation, config) {
  const errors = {
    undeclared: [],
    invalid_type: [],
    missing: []
  }
  const leafEntries = []

  const flatInstance = flatten(instance)
  const flatSchema = flatten(schema._cvtProperties, true)

  Object.keys(flatSchema).forEach(function(name) {
    const schemaItem = flatSchema[name]
    let instanceItem = flatInstance[name]
    if (!(name in flatInstance)) {
      try {
        if (typeof schemaItem.default === 'object' &&
          !Array.isArray(schemaItem.default)) {
          // Missing item may be an object with undeclared children, so try to
          // pull it unflattened from the config instance for type validation
          instanceItem = walk(instance, name)
        } else {
          throw new Error('missing')
        }
      } catch (e) {
        const err = new Error(`configuration param '${name}' missing from config, did you override its parent?`)
        attachErrorMeta(err, config, name, undefined, 'missing')
        errors.missing.push(err)
        return
      }
    }
    delete flatInstance[name]

    // ignore nested keys of schema 'object' properties
    if (schemaItem.format === 'object' || typeof schemaItem.default === 'object') {
      Object.keys(flatInstance)
        .filter(function(key) {
          return key.lastIndexOf(`${name}.`, 0) === 0
        }).forEach(function(key) {
          delete flatInstance[key]
        })
    }

    if (!(typeof schemaItem.default === 'undefined' &&
          instanceItem === schemaItem.default)) {
      try {
        schemaItem._format(instanceItem, config, name)
      } catch (err) {
        attachErrorMeta(err, config, name, instanceItem, 'invalid_type')
        errors.invalid_type.push(err)
      }
    }
    if (schemaItem._hasValueRules) {
      leafEntries.push({
        name: name,
        schemaItem: schemaItem,
        value: instanceItem
      })
    }

    return
  })

  if (config) {
    leafEntries.forEach(function(entry) {
      runValueRules(config, entry.name, entry.value, entry.schemaItem, errors)
    })
    runObjectValidators(config, schema, '', errors)
    if (!config._autoRelations) {
      config._autoRelations = buildAutoRelations(schema)
    }
    runAutoRelations(config, config._autoRelations, errors)
  }

  if (strictValidation) {
    Object.keys(flatInstance).forEach(function(name) {
      const err = new Error(`configuration param '${name}' not declared in the schema`)
      attachErrorMeta(err, config, name, flatInstance[name], 'undeclared')
      errors.undeclared.push(err)
    })
  }

  return errors
}

// helper for asserting that a value is in the list of valid options
function contains(options, x) {
  assert(options.indexOf(x) !== -1,
    `must be one of the possible values: ${JSON.stringify(options)}`)
}

const BUILT_INS_BY_NAME = {
  Object: Object,
  Array: Array,
  String: String,
  Number: Number,
  Boolean: Boolean,
  RegExp: RegExp
}
const BUILT_IN_NAMES = Object.keys(BUILT_INS_BY_NAME)
const BUILT_INS = BUILT_IN_NAMES.map(function(name) {
  return BUILT_INS_BY_NAME[name]
})

function normalizeSchema(name, node, props, fullName, env, argv, sensitive) {
  if (name === '_cvtProperties') {
    throw new Error(`'${fullName}': '_cvtProperties' is reserved word of convict.`)
  }
  const hasPrototypeKey = isObj(node) && Object.prototype.hasOwnProperty.call(node, 'prototype')
  if (name === 'constructor' && hasPrototypeKey || name === '__proto__') {
    throw new Error(`'${fullName}': '${name}' is a reserved schema key`)
  }

  // If the current schema node is not a config property (has no "default"), recursively normalize it.
  if (typeof node === 'object' && node !== null && !Array.isArray(node) &&
    Object.keys(node).length > 0 && !('default' in node)) {
    const childKeys = Object.keys(node).filter(function(k) {
      return !isSchemaMetadataKey(k, node[k])
    })
    props[name] = {
      _cvtProperties: {}
    }
    const objectValidators = collectValidators(node)
    if (objectValidators.length) {
      defineHidden(props[name], '_validators', objectValidators)
    }
    if (typeof node.$domain === 'string' || typeof node._domain === 'string') {
      defineHidden(props[name], '_domain', node.$domain || node._domain)
    }
    childKeys.forEach(function(k) {
      normalizeSchema(k, node[k], props[name]._cvtProperties, `${fullName}.${k}`, env, argv, sensitive)
    })
    return
  } else if (typeof node !== 'object' || Array.isArray(node) ||
    node === null || Object.keys(node).length == 0) {
    // Normalize shorthand "value" config properties
    node = {default: node}
  }

  const o = cloneDeep(node)
  props[name] = o
  const needsFormatContext = typeof node.format === 'function' &&
    BUILT_INS.indexOf(node.format) === -1
  const leafValidators = collectValidators(o)
  if (leafValidators.length) {
    defineHidden(o, '_validators', leafValidators)
  }
  const hasValueRules = leafValidators.length > 0 || VALUE_RULE_KEYS.some(function(key) {
    return o[key] !== undefined && o[key] !== null
  })
  if (hasValueRules) {
    defineHidden(o, '_hasValueRules', true)
  }
  // associate this property with an environmental variable
  if (o.env) {
    if (!env[o.env]) {
      env[o.env] = []
    }
    env[o.env].push(fullName)
  }

  // associate this property with a command-line argument
  if (o.arg) {
    if (argv[o.arg]) {
      throw new Error(`'${fullName}' reuses a command-line argument: ${o.arg}`)
    }
    argv[o.arg] = fullName
  }

  // mark this property as sensitive
  if (o.sensitive === true) {
    sensitive.add(fullName)
  }

  // store original format function
  const format = o.format
  let newFormat

  if (BUILT_INS.indexOf(format) >= 0 || BUILT_IN_NAMES.indexOf(format) >= 0) {
    // if the format property is a built-in JavaScript constructor,
    // assert that the value is of that type
    const Format = typeof format === 'string' ? BUILT_INS_BY_NAME[format] : format
    newFormat = function(x) {
      assert(Object.prototype.toString.call(x) ==
        Object.prototype.toString.call(new Format()), `must be of type ${Format.name}`)
    }
    o.format = Format.name.toLowerCase()

  } else if (typeof format === 'string') {
    // store declared type
    if (!types[format]) {
      throw new Error(`'${fullName}' uses an unknown format type: ${format}`)
    }

    // use a predefined type
    newFormat = types[format]

  } else if (Array.isArray(format)) {
    // assert that the value is a valid option
    newFormat = contains.bind(null, format)

  } else if (typeof format === 'function') {
    newFormat = format

  } else if (format && typeof format !== 'function') {
    throw new Error(`'${fullName}': "format" must be a function or a known format type.`)
  }

  if (!newFormat && !format) {
    // default format is the typeof the default value
    const type = Object.prototype.toString.call(o.default)
    newFormat = function(x) {
      assert(Object.prototype.toString.call(x) == type,
        ' should be of type ' + type.replace(/\[.* |]/g, ''))
    }
  }

  o._format = function(x, config, valuePath) {
    const path = valuePath || fullName
    const context = config && needsFormatContext ?
      makeValidationContext(config, path, o, x) :
      null

    // accept null if allowed before calling any format function
    if (o.nullable && x === null) {
      return
    }

    try {
      if (context) {
        newFormat.call(context, x, context, config)
      } else if (config && needsFormatContext) {
        newFormat.call(config, x, o, config)
      } else {
        newFormat(x, o)
      }
    } catch (e) {
      // attach the value and the property's fullName to the error
      e.fullName = path
      e.value = x
      throw e
    }
  }
}

function sourceMatchesRaw(previous, info, rawValue) {
  if (!previous || previous.source !== info.source) {
    return false
  }
  if (previous.sensitive) {
    return false
  }
  return valuesEqual(previous.rawValue, rawValue)
}

function setFromSource(config, path, rawValue, info) {
  if (sourceMatchesRaw(config._sources[path], info, rawValue)) {
    return
  }
  config.set(path, rawValue, info)
}

function importEnvironment(o) {
  const env = o.getEnv()
  Object.keys(o._env).forEach(function(envStr) {
    if (env[envStr] !== undefined) {
      const ks = o._env[envStr]
      ks.forEach(function(k) {
        setFromSource(o, k, env[envStr], makeSourceInfo('env', envStr))
      })
    }
  })
}

function importArguments(o) {
  const argv = parseArgs(o.getArgs(), {
    configuration: {
      'dot-notation': false
    }
  })
  Object.keys(o._argv).forEach(function(argStr) {
    const k = o._argv[argStr]
    if (argv[argStr] !== undefined) {
      setFromSource(o, k, String(argv[argStr]), makeSourceInfo('argv', argStr))
    }
  })
}

function computeRuntimeOverrides(config) {
  const overrides = new Set()
  const env = config.getEnv()
  Object.keys(config._env).forEach(function(envStr) {
    if (env[envStr] !== undefined) {
      config._env[envStr].forEach(function(path) {
        overrides.add(path)
      })
    }
  })
  const argv = parseArgs(config.getArgs(), {
    configuration: {
      'dot-notation': false
    }
  })
  Object.keys(config._argv).forEach(function(argStr) {
    if (argv[argStr] !== undefined) {
      overrides.add(config._argv[argStr])
    }
  })
  return overrides
}

function addDefaultValues(schema, c, instance, basePath) {
  Object.keys(schema._cvtProperties).forEach(function(name) {
    const p = schema._cvtProperties[name]
    const fullPath = basePath ? basePath + '.' + name : name
    if (p._cvtProperties) {
      const kids = c[name] || {}
      addDefaultValues(p, kids, instance, fullPath)
      c[name] = kids
    } else {
      c[name] = coerce(name, cloneDeep(p.default), schema, instance)
    }
  })
}

function isObj(o) {
  return typeof o === 'object' && o !== null
}

function overlay(from, to, schema, config, sourceInfo, basePath) {
  Object.keys(from).forEach(function(k) {
    const hasPrototypeKey = isObj(from[k]) && Object.prototype.hasOwnProperty.call(from[k], 'prototype')
    if (k === 'constructor' && hasPrototypeKey || k === '__proto__') {
      return
    }
    const fullPath = basePath ? basePath + '.' + k : k
    if (config && config._runtimeOverrides &&
        config._runtimeOverrides.has(fullPath)) {
      return
    }
    // leaf
    if (Array.isArray(from[k]) || !isObj(from[k]) || !schema || schema.format === 'object') {
      to[k] = coerce(k, from[k], schema)
      if (config) {
        recordSource(config, fullPath, sourceInfo || makeSourceInfo('load'), to[k],
          false, from[k])
      }
    } else {
      if (!isObj(to[k])) {
        to[k] = {}
      }
      overlay(from[k], to[k], schema._cvtProperties[k], config, sourceInfo, fullPath)
    }
  })
}

function traverseSchema(schema, path) {
  const ar = path.split('.')
  let o = schema
  while (ar.length > 0) {
    const k = ar.shift()
    if (o && o._cvtProperties && o._cvtProperties[k]) {
      o = o._cvtProperties[k]
    } else {
      o = null
      break
    }
  }

  return o
}

function getFormat(schema, path) {
  const o = traverseSchema(schema, path)
  if (o == null) {
    return null
  }
  if (typeof o.format === 'string') {
    return o.format
  }
  if (o.default != null) {
    return typeof o.default
  }
  return null
}

function coerce(k, v, schema, instance) {
  const format = getFormat(schema, k)

  if (typeof v === 'string') {
    if (custom_converters.has(format)) {
      return custom_converters.get(format)(v, instance, k)
    }
    switch (format) {
    case 'port':
    case 'nat':
    case 'integer':
    case 'int': v = parseInt(v, 10); break
    case 'port_or_windows_named_pipe': v = isWindowsNamedPipe(v) ? v : parseInt(v, 10); break
    case 'number': v = parseFloat(v); break
    case 'boolean': v = String(v).toLowerCase() !== 'false'; break
    case 'array': v = v.split(','); break
    case 'object': v = JSON.parse(v); break
    case 'regexp': v = new RegExp(v); break
    default:
        // TODO: Should we throw an exception here?
    }
  }

  return v
}

function isFiniteNumber(value) {
  return typeof value === 'number' && isFinite(value)
}

function valuesEqual(left, right) {
  if (left === right) {
    return true
  }
  if (left === null || right === null ||
      typeof left !== 'object' || typeof right !== 'object') {
    return false
  }
  try {
    return JSON.stringify(left) === JSON.stringify(right)
  } catch (e) {
    return false
  }
}

function valueAt(config, path) {
  try {
    return config.get(path)
  } catch (e) {
    return undefined
  }
}

function isSensitivePath(config, path) {
  const node = schemaNodeFor(config, path)
  return !!(node && node.sensitive)
}

function resolveRefPath(config, basePath, ref) {
  if (typeof ref !== 'string') {
    return null
  }
  const clean = ref.charAt(0) === '.' ? ref.slice(1) : ref
  if (schemaNodeFor(config, clean)) {
    return clean
  }
  if (basePath) {
    const relative = basePath + '.' + clean
    if (schemaNodeFor(config, relative)) {
      return relative
    }
  }
  return clean
}

function latestSource(config, paths) {
  let result = null
  paths.forEach(function(path) {
    if (!path) {
      return
    }
    const info = getSourceInfo(config, path)
    if (!result || (info.sequence || 0) > (result.info.sequence || 0)) {
      result = {path: path, info: info}
    }
  })
  return result
}

function latestSourceInSubtree(config, path) {
  if (!config || !config._sources) {
    return makeSourceInfo('default')
  }
  let result = null
  Object.keys(config._sources).forEach(function(key) {
    if (path && key !== path && key.lastIndexOf(path + '.', 0) !== 0) {
      return
    }
    const info = config._sources[key]
    if (!result || (info.sequence || 0) > (result.sequence || 0)) {
      result = info
    }
  })
  return result || makeSourceInfo('default')
}

function makeRuleError(config, path, message, type, relatedPath) {
  const err = new Error(message)
  const value = valueAt(config, path)
  attachErrorMeta(err, config, path, value, type || 'constraint')
  if (relatedPath) {
    err.relatedField = relatedPath
    err.relatedPath = relatedPath
    err.relatedColumn = relatedPath.split('.').pop()
    err.relatedValue = valueAt(config, relatedPath)
    const relatedInfo = getSourceInfo(config, relatedPath)
    err.relatedSource = relatedInfo.source
    err.relatedSourceInfo = cloneSourceInfo(relatedInfo)
    err.constraintPair = [path, relatedPath].sort().join('|')
    err.fields = [path, relatedPath]
    const latest = latestSource(config, [path, relatedPath])
    if (latest) {
      err.sourceField = latest.path
      err.changedField = latest.path
    }
    if (latest && (latest.info.sequence || 0) >
        (err.sourceInfo && err.sourceInfo.sequence || 0)) {
      err.source = latest.info.source
      err.sourceType = latest.info.type
      err.sourceName = latest.info.name
      err.origin = latest.info.type
      err.sourceInfo = latest.info
      err.sourcePath = latest.path
      err.sourceField = latest.path
      err.changedField = latest.path
    }
  }
  return err
}

function describeValue(config, path) {
  const value = valueAt(config, path)
  if (isSensitivePath(config, path)) {
    return ''
  }
  if (typeof value === 'undefined') {
    return ''
  }
  return ' (' + JSON.stringify(value) + ')'
}

function runValueRules(config, path, value, node, errors) {
  if (!node) {
    return
  }
  const parentPath = path.lastIndexOf('.') === -1 ? '' : path.slice(0, path.lastIndexOf('.'))
  const checks = [
    {key: 'lessThan', op: '<', message: 'must be less than'},
    {key: 'lt', op: '<', message: 'must be less than'},
    {key: 'lte', op: '<=', message: 'must be less than or equal to'},
    {key: 'atMost', op: '<=', message: 'must be less than or equal to'},
    {key: 'notGreaterThan', op: '<=', message: 'must be less than or equal to'},
    {key: 'maxField', op: '<=', message: 'must be less than or equal to'},
    {key: 'capField', op: '<=', message: 'must be less than or equal to'},
    {key: 'greaterThan', op: '>', message: 'must be greater than'},
    {key: 'gt', op: '>', message: 'must be greater than'},
    {key: 'gte', op: '>=', message: 'must be greater than or equal to'},
    {key: 'atLeast', op: '>=', message: 'must be greater than or equal to'},
    {key: 'notLessThan', op: '>=', message: 'must be greater than or equal to'},
    {key: 'minField', op: '>=', message: 'must be greater than or equal to'},
    {key: 'floorField', op: '>=', message: 'must be greater than or equal to'}
  ]

  checks.forEach(function(check) {
    const target = node[check.key]
    if (target === undefined || target === null) {
      return
    }
    if (typeof target === 'number') {
      if (!isFiniteNumber(Number(value))) {
        return
      }
      const ok = check.op === '<' ? Number(value) < target :
        check.op === '<=' ? Number(value) <= target :
          check.op === '>' ? Number(value) > target : Number(value) >= target
      if (!ok) {
        errors.invalid_type.push(makeRuleError(
          config, path, check.message + ' ' + target, 'constraint'))
      }
      return
    }
    const relatedPath = resolveRefPath(config, parentPath, target)
    if (!relatedPath || !schemaNodeFor(config, relatedPath)) {
      return
    }
    const relatedValue = valueAt(config, relatedPath)
    if (relatedValue === undefined) {
      return
    }
    const left = Number(value)
    const right = Number(relatedValue)
    if (!isFiniteNumber(left) || !isFiniteNumber(right)) {
      return
    }
    const ok = check.op === '<' ? left < right :
      check.op === '<=' ? left <= right :
        check.op === '>' ? left > right : left >= right
    if (!ok) {
      errors.invalid_type.push(makeRuleError(
        config,
        path,
        check.message + ' ' + relatedPath + describeValue(config, relatedPath),
        'constraint',
        relatedPath))
    }
  })

  if (isFiniteNumber(node.min) && isFiniteNumber(Number(value)) && Number(value) < node.min) {
    errors.invalid_type.push(makeRuleError(
      config, path, 'must be greater than or equal to ' + node.min, 'constraint'))
  }
  if (isFiniteNumber(node.max) && isFiniteNumber(Number(value)) && Number(value) > node.max) {
    errors.invalid_type.push(makeRuleError(
      config, path, 'must be less than or equal to ' + node.max, 'constraint'))
  }
  if (isFiniteNumber(node.minimum) && isFiniteNumber(Number(value)) &&
      Number(value) < node.minimum) {
    errors.invalid_type.push(makeRuleError(
      config, path, 'must be greater than or equal to ' + node.minimum, 'constraint'))
  }
  if (isFiniteNumber(node.maximum) && isFiniteNumber(Number(value)) &&
      Number(value) > node.maximum) {
    errors.invalid_type.push(makeRuleError(
      config, path, 'must be less than or equal to ' + node.maximum, 'constraint'))
  }

  const range = node.range
  if (Array.isArray(range) && range.length >= 2 &&
      isFiniteNumber(Number(value))) {
    if (Number(value) < Number(range[0]) || Number(value) > Number(range[1])) {
      errors.invalid_type.push(makeRuleError(
        config,
        path,
        'must be between ' + range[0] + ' and ' + range[1],
        'constraint'))
    }
  } else if (isPlainObject(range) &&
      isFiniteNumber(Number(value))) {
    if (range.min !== undefined && Number(value) < Number(range.min)) {
      errors.invalid_type.push(makeRuleError(
        config, path, 'must be greater than or equal to ' + range.min, 'constraint'))
    }
    if (range.max !== undefined && Number(value) > Number(range.max)) {
      errors.invalid_type.push(makeRuleError(
        config, path, 'must be less than or equal to ' + range.max, 'constraint'))
    }
  }

  const validators = node._validators || []
  validators.forEach(function(validator) {
    const context = makeValidationContext(config, path, node, value)
    try {
      const result = validator.call(context, value, context)
      const results = Array.isArray(result) ? result : [result]
      results.forEach(function(item) {
        if (item === undefined || item === null || item === true) {
          return
        }
        let message = 'must satisfy validation constraint'
        let targetPath = path
        if (typeof item === 'string') {
          message = item
        } else if (item === false) {
          message = 'must satisfy validation constraint'
        } else if (isPlainObject(item)) {
          message = item.message || message
          if (item.field) {
            targetPath = resolveRefPath(config, parentPath, item.field)
          }
        }
        const err = makeRuleError(config, targetPath, message, 'custom')
        if (isPlainObject(item) && item.source) {
          err.source = typeof item.source === 'string' ? item.source : item.source.source
          err.sourceType = typeof item.source === 'string' ? 'custom' : item.source.type
          err.sourceInfo = typeof item.source === 'string' ?
            makeSourceInfo('custom', item.source) : item.source
        }
        errors.invalid_type.push(err)
      })
    } catch (e) {
      const err = makeRuleError(config, path, e.message, 'custom')
      errors.invalid_type.push(err)
    }
  })
}

function objectValidatorResult(config, objectPath, result, errors) {
  if (result === undefined || result === null || result === true) {
    return
  }
  const results = Array.isArray(result) ? result : [result]
  results.forEach(function(item) {
    if (item === undefined || item === null || item === true) {
      return
    }
    let message = 'must satisfy validation constraint'
    let targetPath = objectPath || getDomainFromPath(objectPath)
    if (typeof item === 'string') {
      message = item
    } else if (item === false) {
      message = 'must satisfy validation constraint'
    } else if (isPlainObject(item)) {
      message = item.message || message
      if (item.field) {
        targetPath = resolveRefPath(config, objectPath, item.field)
      }
    }
    const latest = latestSourceInSubtree(config, objectPath)
    const err = new Error(message)
    attachErrorMeta(err, config, targetPath, valueAt(config, targetPath), 'custom')
    err.source = latest.source
    err.sourceType = latest.type
    err.sourceInfo = latest
    if (isPlainObject(item) && item.source) {
      err.source = typeof item.source === 'string' ? item.source : item.source.source
      err.sourceType = typeof item.source === 'string' ? 'custom' : item.source.type
      err.sourceInfo = typeof item.source === 'string' ?
        makeSourceInfo('custom', item.source) : item.source
    }
    errors.invalid_type.push(err)
  })
}

function runObjectValidators(config, schema, path, errors) {
  if (!schema || !schema._cvtProperties) {
    return
  }
  const value = path ? valueAt(config, path) : config._instance
  const validators = schema._validators || []
  validators.forEach(function(validator) {
    const context = makeValidationContext(config, path, schema, value)
    try {
      objectValidatorResult(config, path, validator.call(context, value, context), errors)
    } catch (e) {
      const err = new Error(e.message)
      attachErrorMeta(err, config, path, value, 'custom')
      const latest = latestSourceInSubtree(config, path)
      err.source = latest.source
      err.sourceType = latest.type
      err.sourceInfo = latest
      errors.invalid_type.push(err)
    }
  })
  Object.keys(schema._cvtProperties).forEach(function(name) {
    const child = schema._cvtProperties[name]
    if (child && child._cvtProperties) {
      runObjectValidators(config, child, path ? path + '.' + name : name, errors)
    }
  })
}

function buildAutoRelations(schema) {
  const relations = []
  const seen = {}

  function visit(node, path) {
    if (!node || !node._cvtProperties) {
      return
    }
    const lowerByStem = {}
    const upperByStem = {}
    const allLower = []
    const allUpper = []
    Object.keys(node._cvtProperties).forEach(function(name) {
      const child = node._cvtProperties[name]
      const childPath = path ? path + '.' + name : name
      if (child && child._cvtProperties) {
        visit(child, childPath)
        return
      }
      if (!isNumericSchema(child)) {
        return
      }
      const bound = splitBoundName(name)
      if (!bound) {
        return
      }
      const bucket = bound.side === 'lower' ? lowerByStem : upperByStem
      if (!bucket[bound.stem]) {
        bucket[bound.stem] = []
      }
      const candidate = {name: name, path: childPath}
      bucket[bound.stem].push(candidate)
      if (bound.side === 'lower') {
        allLower.push(candidate)
      } else {
        allUpper.push(candidate)
      }
    })

    Object.keys(lowerByStem).forEach(function(stem) {
      if (!upperByStem[stem]) {
        return
      }
      const lower = lowerByStem[stem][0]
      const upper = upperByStem[stem][0]
      const key = [lower.path, upper.path].sort().join('|')
      if (!seen[key]) {
        seen[key] = true
        relations.push({lower: lower.path, upper: upper.path})
      }
    })

    if (allLower.length === 1 && allUpper.length === 1) {
      const lower = allLower[0]
      const upper = allUpper[0]
      const key = [lower.path, upper.path].sort().join('|')
      if (!seen[key]) {
        seen[key] = true
        relations.push({lower: lower.path, upper: upper.path})
      }
    }
  }

  visit(schema, '')
  return relations
}

function collectSchemaPaths(node, path, result) {
  if (!node || !node._cvtProperties) {
    return
  }
  Object.keys(node._cvtProperties).forEach(function(name) {
    const child = node._cvtProperties[name]
    const childPath = path ? path + '.' + name : name
    if (child && child._cvtProperties) {
      collectSchemaPaths(child, childPath, result)
    } else {
      result.push(childPath)
    }
  })
}

function runAutoRelations(config, relations, errors) {
  relations.forEach(function(relation) {
    const pairKey = [relation.lower, relation.upper].sort().join('|')
    const alreadyReported = errors.invalid_type.some(function(err) {
      return err.constraintPair === pairKey
    })
    if (alreadyReported) {
      return
    }
    const lowerValue = valueAt(config, relation.lower)
    const upperValue = valueAt(config, relation.upper)
    if (!isFiniteNumber(Number(lowerValue)) || !isFiniteNumber(Number(upperValue))) {
      return
    }
    if (Number(lowerValue) <= Number(upperValue)) {
      return
    }
    const message = 'must be less than or equal to ' + relation.upper +
      describeValue(config, relation.upper)
    errors.invalid_type.push(makeRuleError(
      config, relation.lower, message, 'constraint', relation.upper))
  })
}

function loadFile(path) {
  const segments = path.split('.')
  const extension = segments.length > 1 ? segments.pop() : ''
  const parse = parsers_registry[extension] || parsers_registry['*']

  // TODO Get rid of the sync call
  // eslint-disable-next-line no-sync
  return parse(fs.readFileSync(path, 'utf-8'))
}

function walk(obj, path, initializeMissing) {
  if (path) {
    const ar = path.split('.')
    while (ar.length) {
      const k = ar.shift()
      if (initializeMissing && obj[k] == null) {
        obj[k] = {}
        obj = obj[k]
      } else if (k in obj) {
        obj = obj[k]
      } else {
        throw new Error(`cannot find configuration param '${path}'`)
      }
    }
  }

  return obj
}

function normalizeExportOptions(options) {
  if (options === false || options === 'raw' || options === 'reveal' ||
      options === 'plain') {
    return {revealSensitive: true}
  }
  if (options === 'legacy') {
    return {mask: 'legacy'}
  }
  if (typeof options === 'string') {
    return {mask: options}
  }
  return options || {}
}

function maskValue(value, options) {
  if (options && (options.revealSensitive || options.raw ||
      options.showSensitive || options.includeSensitive ||
      options.sensitive === false || options.maskSensitive === false ||
      options.redactSensitive === false ||
      options.mask === 'raw' || options.mask === 'none' ||
      options.mask === false || options.redact === false)) {
    return value
  }
  if (options && (options.mask === 'legacy' || options.mask === 'default')) {
    return '[Sensitive]'
  }
  return maskSensitiveValue(value)
}

function maskInstanceProperties(instance, sensitive, options) {
  const clone = cloneDeep(instance)
  sensitive.forEach(function(key) {
    const path = key.split('.')
    const childKey = path.pop()
    const parentKey = path.join('.')
    const parent = walk(clone, parentKey)
    parent[childKey] = maskValue(parent[childKey], options)
  })
  return clone
}

function maskSchemaObject(schema, sensitive, options) {
  const clone = cloneDeep(schema)

  function visit(node, path) {
    if (!node || typeof node !== 'object') {
      return
    }
    if (node._cvtProperties) {
      Object.keys(node._cvtProperties).forEach(function(name) {
        visit(node._cvtProperties[name], path ? path + '.' + name : name)
      })
      return
    }
    if (node.sensitive || sensitive.has(path)) {
      if (Object.prototype.hasOwnProperty.call(node, 'default')) {
        node.default = maskValue(node.default, options)
      }
    }
  }

  visit(clone, '')
  return clone
}

function ConfigValidationError(message, errors) {
  Error.call(this, message)
  this.name = 'ConvictValidationError'
  this.message = message
  this.errors = errors || []
  if (this.errors.length) {
    this.domain = this.errors[0].domain
    this.field = this.errors[0].field
    this.source = this.errors[0].source
  }
  if (Error.captureStackTrace) {
    Error.captureStackTrace(this, ConfigValidationError)
  }
}
ConfigValidationError.prototype = Object.create(Error.prototype)
ConfigValidationError.prototype.constructor = ConfigValidationError

/**
 * @returns a config object
 */
const convict = function convict(def, opts) {

  // TODO: Rename this `rv` variable (supposedly "return value") into something
  // more meaningful.
  const rv = {
    /**
     * Gets the array of process arguments, using the override passed to the
     * convict function or process.argv if no override was passed.
     */
    getArgs: function() {
      return opts && opts.args || process.argv.slice(2)
    },

    /**
     * Gets the environment variable map, using the override passed to the
     * convict function or process.env if no override was passed.
     */
    getEnv: function() {
      return opts && opts.env || process.env
    },

    /**
     * Exports all the properties (that is the keys and their current values) as
     * JSON. Sensitive values are redacted by default. Pass
     * {revealSensitive: true} (or {mask: 'raw'}) only for trusted callers.
     */
    getProperties: function(options) {
      options = normalizeExportOptions(options)
      return maskInstanceProperties(this._instance, this._sensitive, options)
    },

    /**
     * Explicit escape hatch for trusted callers that need the raw values.
     */
    getRawProperties: function() {
      return cloneDeep(this._instance)
    },

    getEffectiveProperties: function(options) {
      return this.getProperties(options)
    },

    toObject: function(options) {
      return this.getProperties(options)
    },

    export: function(options) {
      return this.getProperties(options)
    },

    dump: function(options) {
      return this.getProperties(options)
    },

    toJSON: function(options) {
      return this.getProperties(options)
    },

    /**
     * Exports all the properties (that is the keys and their current values) as
     * a JSON string, with sensitive values masked. Sensitive values are masked
     * even if they aren't set, to avoid revealing any information.
     */
    toString: function(options) {
      options = normalizeExportOptions(options)
      return JSON.stringify(
        maskInstanceProperties(this._instance, this._sensitive, options),
        null,
        2
      )
    },

    /**
     * Exports the schema as JSON.
     */
    getSchema: function(options) {
      options = normalizeExportOptions(options)
      return JSON.parse(JSON.stringify(
        maskSchemaObject(this._schema, this._sensitive, options)
      ))
    },

    /**
     * Exports the schema as a JSON string
     */
    getSchemaString: function(options) {
      options = normalizeExportOptions(options)
      return JSON.stringify(
        maskSchemaObject(this._schema, this._sensitive, options),
        null,
        2
      )
    },

    /**
     * Returns provenance for a field, including the exact source that most
     * recently changed it.
     */
    getSource: function(path) {
      return cloneSourceInfo(getSourceInfo(this, path))
    },

    source: function(path) {
      return this.getSource(path)
    },

    getProvenance: function(path) {
      return this.getSource(path)
    },

    getSourceMap: function() {
      const result = {}
      const paths = []
      collectSchemaPaths(this._schema, '', paths)
      paths.forEach(function(path) {
        result[path] = cloneSourceInfo(getSourceInfo(this, path))
      }, this)
      Object.keys(this._sources).forEach(function(path) {
        if (!result[path]) {
          result[path] = cloneSourceInfo(this._sources[path])
        }
      }, this)
      return result
    },

    getSources: function() {
      return this.getSourceMap()
    },

    getSourceHistory: function(path) {
      return cloneDeep(this._sourceHistory[path] || [])
    },

    explain: function(path) {
      const info = this.getSource(path)
      return {
        domain: getDomainFromPath(path),
        field: path,
        source: info.source,
        sourceType: info.type,
        history: this.getSourceHistory(path)
      }
    },

    /**
     * @returns the current value of the name property. name can use dot
     *     notation to reference nested values
     */
    get: function(path) {
      const o = walk(this._instance, path)
      return cloneDeep(o)
    },

    /**
     * @returns the default value of the name property. name can use dot
     *     notation to reference nested values
     */
    default: function(path) {
      // The default value for FOO.BAR.BAZ is stored in `_schema._cvtProperties` at:
      //   FOO._cvtProperties.BAR._cvtProperties.BAZ.default
      path = path.split('.').join('._cvtProperties.') + '.default'
      const o = walk(this._schema._cvtProperties, path)
      return cloneDeep(o)
    },

    /**
     * Resets a property to its default value as defined in the schema
     */
    reset: function(prop_name) {
      this.set(prop_name, this.default(prop_name), makeSourceInfo('default'))
    },

    /**
     * @returns true if the property name is defined, or false otherwise
     */
    has: function(path) {
      try {
        const r = this.get(path)
        // values that are set but undefined return false
        return typeof r !== 'undefined'
      } catch (e) {
        return false
      }
    },

    /**
     * Sets the value of name to value. name can use dot notation to reference
     * nested values, e.g. "database.port". If objects in the chain don't yet
     * exist, they will be initialized to empty objects
     */
    set: function(k, v, source) {
      const path = k.split('.')
      for (let i = 0; i < path.length; i++) {
        if (path[i] === 'constructor' && path[i + 1] === 'prototype' || path[i] === '__proto__') {
          return this
        }
      }

      const rawValue = v
      v = coerce(k, v, this._schema, this)
      const childKey = path.pop()
      const parentKey = path.join('.')
      const parent = walk(this._instance, parentKey, true)
      const info = normalizeSourceInfo(source, 'set')
      const previous = this._sources[k]
      if (previous && previous.source === info.source &&
          valuesEqual(parent[childKey], v)) {
        return this
      }
      parent[childKey] = v
      recordSource(this, k, info, v, false, rawValue)
      return this
    },

    /**
     * Loads and merges a JavaScript object into config
     */
    load: function(conf, source) {
      const info = normalizeSourceInfo(source, 'load')
      this._runtimeOverrides = computeRuntimeOverrides(this)
      overlay(conf, this._instance, this._schema, this, info)
      // environment and arguments always overrides config files
      importEnvironment(rv)
      importArguments(rv)
      if (this._autoValidate) {
        this.validate({allowed: ALLOWED_OPTION_STRICT})
      }
      return this
    },

    /**
     * Loads and merges one or multiple JSON configuration files into config
     */
    loadFile: function(paths, source) {
      const self = this
      if (!Array.isArray(paths)) {
        paths = [paths]
      }
      this._runtimeOverrides = computeRuntimeOverrides(this)
      paths.forEach(function(path) {
        // Support empty config files #253
        const result = loadFile(path)
        if (result) {
          const explicit = source
          const info = explicit ?
            normalizeSourceInfo(explicit, 'file') :
            makeSourceInfo('file', path)
          overlay(result, self._instance, self._schema, self, info)
        }
      })
      // environment and arguments always overrides config files
      importEnvironment(rv)
      importArguments(rv)
      if (this._autoValidate) {
        this.validate({allowed: ALLOWED_OPTION_STRICT})
      }
      return this
    },

    /**
     * Validates config against the schema used to initialize it
     */
    validate: function(options) {
      options = options || {}

      options.allowed = options.allowed || ALLOWED_OPTION_WARN

      if (options.output && typeof options.output !== 'function') {
        throw new Error('options.output is optional and must be a function.')
      }

      const output_function = options.output || global.console.log

      const errors = validate(this._instance, this._schema, options.allowed, this)
      this._lastValidationErrors = errors

      if (errors.invalid_type.length + errors.undeclared.length + errors.missing.length) {
        const sensitive = this._sensitive
        const config = this

        const fillErrorBuffer = function(errors) {
          let err_buf = ''
          for (let i = 0; i < errors.length; i++) {

            if (err_buf.length) {
              err_buf += '\n'
            }

            const e = errors[i]
            const nested = typeof e.message === 'string' && e.message.indexOf('source=') !== -1
            if (nested) {
              const lines = e.message.split('\n').map(function(line) {
                let match = /^([^:]+): ([^:]+): source=([^:]+): (.*)$/.exec(line)
                if (match) {
                  const subject = match[1] === match[2] ?
                    match[2] : match[1] + ': ' + match[2]
                  return subject + ': ' + match[4] + ' [source=' + match[3] + ']'
                }
                match = /^([^:]+): source=([^:]+): (.*)$/.exec(line)
                if (!match) {
                  return line
                }
                return match[1] + ': ' + match[3] + ' [source=' + match[2] + ']'
              })
              err_buf += (e.fullName ? e.fullName + ': ' : '') + lines.join('\n')
              continue
            }
            const domain = e.domain || getDomainFromPath(e.fullName || '')
            const field = e.field || e.fullName || ''
            const info = e.sourceInfo || getSourceInfo(config, field)
            const source = e.source || info && info.source || 'unknown'

            if (domain) {
              err_buf += domain + ': '
            }
            if (field && field !== domain) {
              err_buf += field + ': '
            }
            err_buf += 'source=' + source + ': '
            if (e.message) {
              err_buf += e.message
            }
            if (e.value && !sensitive.has(e.fullName)) {
              err_buf += ': value was ' + JSON.stringify(e.value)
            }
          }
          return err_buf
        }

        const types_err_buf = fillErrorBuffer(errors.invalid_type)
        const params_err_buf = fillErrorBuffer(errors.undeclared)
        const missing_err_buf = fillErrorBuffer(errors.missing)

        const output_err_bufs = [types_err_buf, missing_err_buf]

        if (options.allowed === ALLOWED_OPTION_WARN && params_err_buf.length) {
          let warning = 'Warning:'
          if (process.stdout.isTTY) {
            // Write 'Warning:' in bold and in yellow
            const SET_BOLD_YELLOW_TEXT = '\x1b[33;1m'
            const RESET_ALL_ATTRIBUTES = '\x1b[0m'
            warning = SET_BOLD_YELLOW_TEXT + warning + RESET_ALL_ATTRIBUTES
          }
          output_function(warning + ' ' + params_err_buf)
        } else if (options.allowed === ALLOWED_OPTION_STRICT) {
          output_err_bufs.push(params_err_buf)
        }

        const output = output_err_bufs
          .filter(function(str) {
            return str.length
          })
          .join('\n')

        if (output.length) {
          throw new ConfigValidationError(output, [].concat(
            errors.invalid_type,
            errors.missing,
            errors.undeclared
          ))
        }

      }
      return this
    },

    /**
     * Collects validation errors without throwing.
     */
    getValidationErrors: function(options) {
      options = options || {}
      const errors = validate(
        this._instance,
        this._schema,
        options.allowed || ALLOWED_OPTION_WARN,
        this
      )
      this._lastValidationErrors = errors
      return [].concat(errors.invalid_type, errors.missing, errors.undeclared)
    },

    isValid: function(options) {
      return this.getValidationErrors(options).length === 0
    },

    check: function(options) {
      return this.isValid(options)
    }
  }

  // If the definition is a string treat it as an external schema file
  if (typeof def === 'string') {
    rv._def = loadFile(def)
  } else {
    rv._def = def
  }

  // build up current config from definition
  rv._schema = {
    _cvtProperties: {}
  }

  rv._env = {}
  rv._argv = {}
  rv._sensitive = new Set()
  rv._sources = Object.create(null)
  rv._sourceHistory = Object.create(null)
  rv._sourceSequence = 0
  rv._autoValidate = !!(opts && (opts.autoValidate ||
    opts.validateOnLoad || opts.failFast))
  rv._lastValidationErrors = {
    undeclared: [],
    invalid_type: [],
    missing: []
  }

  Object.keys(rv._def).forEach(function(k) {
    normalizeSchema(k, rv._def[k], rv._schema._cvtProperties, k, rv._env, rv._argv,
      rv._sensitive)
  })
  rv._autoRelations = buildAutoRelations(rv._schema)

  rv._instance = {}
  addDefaultValues(rv._schema, rv._instance, rv)
  importEnvironment(rv)
  importArguments(rv)
  if (rv._autoValidate) {
    rv.validate({allowed: ALLOWED_OPTION_STRICT})
  }

  return rv
}

/**
 * Adds a new custom format
 */
convict.addFormat = function(name, validate, coerce) {
  if (typeof name === 'object') {
    validate = name.validate
    coerce = name.coerce
    name = name.name
  }
  if (typeof validate !== 'function') {
    throw new Error(`Validation function for '${name}' must be a function.`)
  }
  if (coerce && typeof coerce !== 'function') {
    throw new Error(`Coerce function for '${name}' must be a function.`)
  }
  types[name] = validate
  if (coerce) {
    custom_converters.set(name, coerce)
  }
}

/**
 * Adds new custom formats
 */
convict.addFormats = function(formats) {
  Object.keys(formats).forEach(function(type) {
    convict.addFormat(type, formats[type].validate, formats[type].coerce)
  })
}

/**
 * Adds a new custom file parser
 */
convict.addParser = function(parsers) {
  if (!Array.isArray(parsers)) {
    parsers = [parsers]
  }

  parsers.forEach(function(parser) {
    if (!parser) {
      throw new Error('Invalid parser')
    }
    if (!parser.extension) {
      throw new Error('Missing parser.extension')
    }
    if (!parser.parse) {
      throw new Error('Missing parser.parse function')
    }

    if (typeof parser.parse !== 'function') {
      throw new Error('Invalid parser.parse function')
    }

    const extensions = !Array.isArray(parser.extension) ? [parser.extension] : parser.extension
    extensions.forEach(function(extension) {
      if (typeof extension !== 'string') {
        throw new Error('Invalid parser.extension')
      }
      parsers_registry[extension] = parser.parse
    })
  })
}

convict.ValidationError = ConfigValidationError
convict.sensitiveFingerprint = sensitiveFingerprint
convict.maskSensitive = maskSensitiveValue

module.exports = convict
