import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {dirname, join, resolve} from 'node:path'
import {runInNewContext} from 'node:vm'

export function original(t) {
  const base=process.env.PILOT_MODULES || resolve(dirname(process.execPath),'node_modules/npm/node_modules')
  const dir=join(base,t.id)
  assert.equal(JSON.parse(readFileSync(join(dir,'package.json'),'utf8')).version,t.version)
  return readFileSync(join(dir,t.entry),'utf8').replaceAll('\r\n','\n')
}

export function apply(src,delta){
  if(!delta) return src
  const lines=src.match(/[^\n]*\n|[^\n]+$/g)
  let at=0,out=''
  for(const op of delta){
    if(typeof op==='string') out+=op
    else {
      if(op>0) out+=lines.slice(at,at+op).join('')
      at+=Math.abs(op)
    }
  }
  assert.equal(at,lines.length)
  return out
}
// Only trusted local library releases and reviewed patches are executed.
export function load(src){
  const module={exports:{}}
  // The submitted probes supply host RegExp objects to balanced-match.
  runInNewContext(src,{module,exports:module.exports,RegExp,process:{platform:process.platform}},{timeout:1500})
  return module.exports
}
