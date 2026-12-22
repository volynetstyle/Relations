// Additional checks authored after the three arms finished. Not a blind pre-registered suite.
export const holdout = {
  ms: [
    f => f('.25wks') === 151200000,
    f => f('-2 WK') === -1209600000,
    f => f('3wkss') === undefined && f(60000) === '1m',
  ],
  archy: [
    f => f({label:-2.25}) === '-2.25\n',
    f => f({label:12,nodes:[{label:0}]},'',{unicode:false}) === '12\n`-- 0\n',
    f => f({label:'a\nb'}) === 'a\n  b\n',
  ],
  'path-key': [
    f => f({platform:'win32',env:{path:'1',PaTH:'2',PATHEXT:'3'}})==='PaTH',
    f => f({platform:'win32',env:{PATHEXT:'3'}})==='Path',
    f => f.default({platform:'darwin',env:{path:'x'}})==='PATH',
  ],
  abbrev: [
    f => f(Object.freeze(['bravo','alpha'])).b === 'bravo',
    f => f(Object.freeze([23,31]))['2'] === '23',
    f => {const a=[2,'abc',2]; f(a); return JSON.stringify(a)==='[2,"abc",2]'},
  ],
  'balanced-match': [
    f => f(/nope/,/\]/,'start null middle ]') === undefined,
    f => f(/\[/,/nope/,'[middle null end') === undefined,
    f => f('null','!','nullhello!').body === 'hello' && f(/\[/,/\]/,'[[a]]').body==='[a]',
  ],
  'is-fullwidth-code-point': [
    f => !f(null) && !f(true) && !f(new Number(19968)),
    f => !f(0x1100+0.1) && !f('0x1100'),
    f => f(0x1100) && f(0x3fffd) && !f(0x303f) && !f(33),
  ],
  ini: [
    f => f.stringify({s:{k:[8],b:9}},{align:true,bracketedArray:false,platform:'linux'})==='[s]\nk = 8\nb = 9\n',
    f => f.stringify({abc:[1],a:2},{align:true,bracketedArray:false,platform:'win32'})==='abc = 1\r\na   = 2\r\n',
    f => f.stringify({x:[1],y:2},{align:true,platform:'linux'})==='x[] = 1\ny   = 2\n',
  ],
  'text-table': [
    f => f([[1,12],[22,3]],{hsep:'',align:['r','r']})===' 112\n22 3',
    f => f([['','abc'],['x','de']],{hsep:''})===' abc\nxde',
    f => f([['a','b']],{hsep:' | '})==='a | b',
  ],
  'json-stringify-nice': [
    f => f({q:{b:1,a:2}},null,0)==='{"q":{"a":2,"b":1}}',
    f => f({z:1,a:2,c:3},['c','z'],0)==='{"c":3,"z":1,"a":2}',
    f => f([3,2],null,0)==='[3,2]',
  ],
  cssesc: [
    f => f('',{wrap:true,quotes:'double'})==='""',
    f => f("a'b",{wrap:true,quotes:'double'})==='"a\'b"',
    f => f('2fast',{wrap:true,quotes:'double',isIdentifier:true})===f('2fast',{isIdentifier:true}),
  ],
}
