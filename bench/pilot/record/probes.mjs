// Reviewed third probes from the recorded agent proposals.
export const extra = {
  "ms": f => f('1.5 Wk') === 907200000,
  "archy": f => f({label:'p',nodes:[{label:0}]}).includes('0\n'),
  "path-key": f => f({platform:'win32',env:{PaTh:'x',PATH:''}}) === 'PATH',
  "abbrev": f => {const a=['a',3]; const r=f(a); return a[0]==='a' && a[1]===3 && r['3']==='3'},
  "balanced-match": f => f(/XX/,/YY/,'nullnull') === undefined,
  "is-fullwidth-code-point": f => f([19968]) === false,
  "ini": f => f.stringify({ab:[1],xyz:2},{align:true,bracketedArray:false,platform:'linux'}) === 'ab  = 1\nxyz = 2\n',
  "text-table": f => f([['a','b','c']],{hsep:''}) === 'abc',
  "json-stringify-nice": f => f({},null,0) === '{}',
  "cssesc": f => f('abc',{quotes:'double',wrap:true}) === '"abc"',
}
