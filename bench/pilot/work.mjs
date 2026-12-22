import { tasks } from './tasks.mjs'
import { readFileSync, writeFileSync, mkdirSync, existsSync, appendFileSync, cpSync } from 'node:fs'
import { createRequire } from 'node:module'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import assert from 'node:assert/strict'

const require = createRequire(import.meta.url)
const [arm, op, ...ids] = process.argv.slice(2)
const root = fileURLToPath(new URL('../../.lake/pilot/', import.meta.url))
const arms = ['ordinary','exhaustive','gated']
const dir = join(root,arm)
const read = path => readFileSync(path,'utf8')
const json = path => JSON.parse(read(path))
const log = (event, id='', data={}) => appendFileSync(join(dir,'events.jsonl'),
  JSON.stringify({time:Date.now(), event,id,...data})+'\n')

if(arm==='prepare'){
  const base = process.env.PILOT_MODULES || resolve(dirname(process.execPath),'node_modules/npm/node_modules')
  for(const t of tasks) assert.equal(json(join(base,t.id,'package.json')).version,t.version)
  for(const label of [...arms,'original']){
    const d=join(root,label)
    if(existsSync(d)) throw Error('Use a fresh pilot workspace to preserve outcomes')
    mkdirSync(d,{recursive:true})
    for(const t of tasks) cpSync(join(base,t.id),join(d,t.id),{recursive:true})
  }
  console.log('Prepared',tasks.length,'packages in each arm')
  process.exit(0)
}
assert(arms.includes(arm))
const selected = ids.length ? ids.map(id=>tasks.find(t=>t.id===id)) : tasks
if(op==='start'){
  log('start')
  for(const t of tasks) console.log(t.id,t.entry,t.goal,'\nA:',String(t.a),'\nB:',String(t.b),'\nSmoke:',String(t.smoke))
} else if (op==='finish') {
  log('finish')
} else {
  for(const t of selected) {
    const path=join(dir,t.id,t.entry)
    const original=read(join(root,'original',t.id,t.entry))
    const edited=read(path)!==original
    if(op==='source'||op==='manifest'){
      const text=read(op==='source'?path:join(dir,t.id,'package.json'))
      log(op,t.id,{bytes:Buffer.byteLength(text),edited})
      console.log(t.id, text)
    } else if(['a','b','smoke','verify'].includes(op)){
      for(const key of op==='verify'?['a','b','smoke']:[op]){
        let ok=false
        try {ok=t[key](require(path))===true} catch (err) {console.log(err.message)}
        log(key,t.id,{ok,edited,verify:op==='verify'})
        console.log(t.id,key,ok)
      }
    } else throw Error(op)
  }
}
