"use strict";
const byId = id => document.getElementById(id);
async function openIndex() {
  const bytes = Uint8Array.from(atob(byId("proof").textContent), c => c.charCodeAt(0));
  byId("proof").remove();
  const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream("gzip"));
  const data = await new Response(stream).json();
  render(data);
}
openIndex().catch(error => {
  byId("title").textContent = "This index requires a browser with gzip decompression support.";
  byId("location").textContent = String(error);
});

function render({D,src,files,titles,marks,sections}) {
const label = i => D[i][0].split(".").pop();
const pad = n => String(n).padStart(2,"0");
const fmt = i=>i.toLocaleString("en-US");
const names=D.map(d=>d[0].toLowerCase());
const rx=/^Audit43\.(?:Binary\.)?/;
const full = i => D[i][0].replace(rx,"");
const desc = i => full(i).split(".").slice(0,-1).join(".");
const next=D.map(()=>[]);
D.forEach((d,i)=>d[5].forEach(x=>next[x].push(i)));
const node=(tag,txt,cls)=>{
  const e=document.createElement(tag); if(txt!=null)e.textContent=txt;
  if(cls)e.className=cls; return e;
};
const add=(p,tag,txt,cls)=>{const e=node(tag,txt,cls);p.append(e);return e};
const section=byId("section");
const query=byId("query"), chapter=byId("chapter"), code=byId("code");
let current=0, context=false;
const title=i=>i?pad(i)+"  "+titles[i]:"00  Coefficient equations";
const link=(i,txt,cls)=>{
  const a=node("a",txt,cls); a.href="#"+i;
  a.title=D[i][0]+" · "+files[D[i][1]]+" · "+D[i][2];
  return a;
};
function slot(i,txt,detail=true) {
  const a=link(i,"","slot"+(i===current?" active":""));
  add(a,"em",pad(D[i][1]));
  a.append(txt);
  if(detail)add(a,"small",(desc(i)?desc(i)+" · ":"")+"line "+D[i][2]);
  return a;
}
function rows(p,idx,limit,detail=true) {
  let from=0;
  const more=node("button","");
  function page() {
    more.remove();
    const end=Math.min(idx.length,from+limit);
    for(;from<end;from++){
      const i=idx[from];p.append(slot(i,label(i),detail));
    }
    if(end<idx.length) {
      more.textContent="Show more ("+fmt(idx.length-end)+" left)";
      p.append(more);
    }
  }
  more.onclick=page;page();
}
function search(){
  const q=query.value.trim().toLowerCase(), parts=q.split(/\s+/), choice=+chapter.value;
  const p=byId("navlinks");p.replaceChildren();
  const note=byId("section-note");note.replaceChildren();
  if(+section.value>=1) {
    const n=+section.value;
    const [heading,pg,ids,caption]=sections[n-1];
    byId("hint").textContent="Lean entry points";
    const anchor=add(note,"a","§"+n+" · "+heading+" (p. "+pg+")");
    anchor.href="Binary43_book.pdf#page="+pg;
    anchor.target="_blank";anchor.rel="noopener";
    if(caption)add(note,"p",caption);
    rows(p,ids,5);

    return;
  }
  if(!q && choice===-1){
    byId("hint").textContent="Start here";
    for(const [txt,i] of marks)p.append(slot(i,txt,false));
    return;
  }
  const ids=[];
  for(let i=0;i<D.length;i++)
    if((choice<0 || choice===D[i][1]) && parts.every(s=>names[i].includes(s)))ids.push(i);
  if(q){
    const score=i=>names[i]===q||names[i].endsWith("."+q)?0:
      names[i].slice(names[i].lastIndexOf(".")+1).startsWith(q)?1:2;
    ids.sort((a,b)=>score(a)-score(b));
  }
  byId("hint").textContent=fmt(ids.length)+(ids.length===1?" match":" matches");
  if(!ids.length)add(p,"p","Try a shorter name or clear the chapter filter.","small");
  rows(p,ids,45);
}
const esc=s=>s.replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;");
function highlight(s){
  let x=esc(s);
  if(s.length>600 || /^\s*(--|\/-)/.test(s))
    return s.length>600?x:'<span class="remark">'+x+'</span>';
  return x.replace(/\b(theorem|lemma|inductive|definition|def|by|where|structure|class|namespace|private|section|end|noncomputable|instance|open|abbrev|import|let|have|show|exact|apply|obtain|from|if|then|else)\b/g,'<span class="kw">$1</span>').replace(/(→|∀|∃|:=|≤|∧|∨)/g,'<span class="op">$1</span>');
}
function source(){
  const [,m,line,len]=D[current];
  const lo=context?1:line,hi=context?src[m].length:line+len-1;
  const html=[];
  for(let n=lo;n<=hi;n++)
    html.push('<div data-n="'+n+'"'+(context&&n>=line&&n<line+len?' class="focus"':'')+'>'+highlight(src[m][n-1])+'</div>');
  code.innerHTML=html.join("");
  byId("context").textContent=context?"Show declaration":"Show chapter";
  code.scrollLeft=0;code.scrollTop=0;
  if(context) {
    const h=code.children[line-1];
    code.scrollTop=h.offsetTop-code.children[0].offsetTop-68;
  }
}
function route(){
  const i=current;
  byId("path").hidden=i===0;
  const p=byId("route"); p.replaceChildren();
  const path=[];
  for(let j=i;j>=0;j=D[j][6])path.unshift(j);
  for(const k of path){
    if(k===i)add(p,"span",label(k));
    else p.append(link(k,label(k)));
  }
}
function related(p,t,verb,ids){
  byId(t).textContent=verb+" · "+fmt(ids.length);
  const box=byId(p);box.replaceChildren();
  if(ids.length===0)add(box,"p",current===0?"This is the main theorem.":"No other indexed declarations.","small");
  else rows(box,ids,28);
}
function show(){
  const k=Number(location.hash.slice(1));
  current=Number.isInteger(k)&&k>=0&&k<D.length?k:0;
  const [name,m,n,len,kind,deps]=D[current];
  document.title=label(current)+" · Binary 4 × 4";
  byId("title").textContent=label(current);
  byId("namespace").textContent=name.split(".").slice(0,-1).join(".");
  const kindText=({def:"definition",thm:"theorem",induct:"inductive type",ctor:"constructor"})[kind];
  byId("location").textContent=(m?"Chapter "+pad(m):"Root file")+" · "+titles[m]+" · "+(D[current][7]?"private ":"")+kindText;
  byId("where").textContent=files[m]+"  ·  "+(len===1?"line "+n:"lines "+n+"–"+(n+len-1));
  context=false;source();route();
  related("dependencies","uses","Uses",deps);
  related("users","by","Used by",next[current]);
  search();
}
byId("count").textContent=fmt(D.length)+" source entries";
add(chapter,"option","All chapters").value="-1";
titles.forEach((s,i)=>add(chapter,"option",title(i)).value=String(i));
chapter.value="-1";
add(section,"option","Browse by manuscript section").value="0";
sections.forEach(([s],i)=>add(section,"option","§"+(i+1)+"  "+s).value=String(i+1));
section.value="0";
section.onchange=()=>{query.value="";chapter.value="-1";search()};
query.oninput=chapter.onchange=()=>{section.value="0";search()};
byId("context").onclick=()=>{context=!context;source()};
byId("wrap").onclick=()=>{
  const wrapped=code.classList.toggle("wrap");
  byId("wrap").textContent=wrapped?"Unwrap lines":"Wrap lines";
};
window.addEventListener("hashchange",()=>{
  show();
  if(window.innerWidth>810)window.scrollTo(0,0);
  else byId("title").scrollIntoView({block:"start"});
});
show();
}
