"""Build the optional offline proof index after running Deps.lean."""
from pathlib import Path
from collections import deque
from html import escape
import base64
import csv
import gzip
import json
import re

here = Path(__file__).resolve().parent
base = here.parent
M={i:m for i,m,*_ in (l.rstrip().split('\t') for l in Path('.lake/index/modules.tsv').read_text().splitlines()) if m}
D={n:(M[i],k,s,deps) for i,n,k,s,r,*deps in (l.split('\t') for l in Path('.lake/index/edges.tsv').read_text().splitlines())}
def closure(S,f):
    seen=set(S)
    todo=list(seen)
    while todo:
        n=todo.pop()
        for q in f(n):
            if q not in seen:todo.append(q);seen.add(q)
    return seen
root='BinaryMM.coefficient_bound'
live=closure([root],lambda n:D[n][3])
def rl(s):
    a,b=map(lambda x:int(x.split(':')[0]),s.split('-'))
    return (a,b-a+1)

# Restrict to project declarations with a Lean source range in the proof of the root theorem.
# Edges collapse paths through unlocated generated declarations.
N={n for n in live if D[n][2]}
def key(n):
    m,k,s,e=D[n]
    return (n!=root,m!='BinaryMM',m,rl(s),n)
items=sorted(N,key=key)
index={n:i for i,n in enumerate(items)}
assert items[0]==root
mod=['BinaryMM']+sorted(m for m in set(M.values()) if '.C' in m)
assert len(mod)==45
paths=[Path(m.replace('.','/')+'.lean') for m in mod]
sources=[(base/x).read_text().splitlines() for x in paths]
chapters=['Coefficient equations']+[re.search(r'^# \d+\. (.+)$',(base/x).read_text(),re.M).group(1) for x in paths[1:]]
def shorten(n):
    return re.sub(r'^_private\.BinaryMM(?:\.C\w+)?\.0\.','',n)
def fan(n):
    stack=set(D[n][3])
    seen={n}
    out=set()
    while stack:
        b=stack.pop()
        if b in seen:continue
        seen.add(b)
        if b in N:out.add(b)
        else:stack.update(D[b][3])
    return sorted((index[t] for t in out), key=lambda i:(D[items[i]][1]!='thm',shorten(items[i]).split('.')[-1],shorten(items[i])))
records=[]
for n in items:
    m,k,r,e=D[n]
    j=mod.index(m)
    a,l=rl(r)
    assert a>=1 and a+l-1<=len(sources[j])
    records.append([shorten(n),j,a,l,k,fan(n),-1,n.startswith('_private.')])
seen={0}
q=deque([0])
depth=[0]*len(records)
while q:
    i=q.popleft()
    for j in records[i][5]:
        if j not in seen:
            records[j][6]=i
            depth[j]=depth[i]+1
            seen.add(j)
            q.append(j)
assert len(seen)==len(items)
landmarks=[(short,i) for short,name in [
('4,096 equations',root),
('Matrix product','Audit43.Binary.matrix_multiplication'),
('Trace form','Audit43.Binary.rank43'),
('Last plane','Audit43.Binary.Eight.Early.PlaneRise.no_twelve'),
('Two supports','Audit43.Binary.Eight.Global.rank43_of_supports'),
('Nineteen positions','Audit43.Binary.Nineteen.six_off'),
('Three rows','Audit43.Binary.Eight.Early.FrobeniusRows.six_extra'),
('Common kernel','Audit43.Growth.common5'),
('Final inequality','Audit43.Binary.Eight.Global.Five.exclude'),
('Weight maxima','Audit43.Binary.Eight.Global.Five.peak'),
('Final integer sum','Audit43.Binary.Eight.Global.Five.net'),
] for i in [index[name]]]
print('landmarks',landmarks)
print('max depth',max(depth),'edges',sum(len(a[5]) for a in records),'nodes',len(records))
for l,i in landmarks:
    if l=='Final inequality':
        print(l,end='  ')
        while i>=0:
            print(records[i][0].split('.')[-1],end='  ')
            i=records[i][6]
        print()
data=dict(D=records,src=sources,files=[str(p) for p in paths],titles=chapters,marks=landmarks)

# The manuscript proceeds in a different order from the Lean modules.
# Use declaration names as keys so source edits cannot silently invalidate line numbers.
target = Path('.lake/index')
lookup = {r[0]: i for i, r in enumerate(records)}
assert len(lookup) == len(records), "Ambiguous declaration name"
book = (base/'docs/Binary43_book.tex').read_text()
parts = {}
for match in re.finditer(r'\\unitpart\{(\w+)\}\{([^}]+)\}\s*\\sct\{(\d+)\}', book):
    number, title, first = match.groups()
    parts[int(first)] = (number, title)
assert len(parts) == 10
sections = []
with (here/'Sections.tsv').open() as fh:
    for row in csv.DictReader(fh, delimiter='\t'):
        n = int(row['section'])
        assert n == len(sections)+1
        title = row['title']
        assert f'\\sct{{{n}}}{{{title}}}' in book, title
        ids = [lookup[name] for name in row['declarations'].split()]
        assert ids
        caption = {
            2: "The general growth estimate is a paper result. Lean proves the instances needed for 43.",
            57: "Lean first excludes weights four and five. The manuscript treats weights four through seven together in §60.",
            60: "The order of the weight and support exclusions differs in the formal proof.",
            96: "Five Fourier inequalities give the final contradiction in Chapter 30.",
        }.get(n, "")
        sections.append([title, int(row['page']), ids, caption])
assert len(sections) == len(re.findall(r'\\sct\{\d+\}', book)) == 97
data['sections'] = sections
html = [(here/'ReadingMap.html.in').read_text(), '<nav aria-label="Parts">']
for number, part in parts.values():
    html.append(f'<a href="#part{number}"><span>{number}</span>{escape(part)}</a>')
html.append('</nav><main>')
md = ['# From the manuscript to Lean', '',
      'The [manuscript](Binary43_book.pdf) and the Lean proof take different routes in a few places. '
      'The links below point to the closest formal arguments. The first number in each link is the chapter, '
      'the second is the line. Open [ReadingMap.html](ReadingMap.html) locally for the interactive version.']
with (target/'Locations.tsv').open('w') as fh:
    rows = csv.writer(fh, delimiter='\t', lineterminator='\n')
    rows.writerow(['section','page','title','declaration','chapter','chapter_line','index_id'])
    for n, (title, page, ids, caption) in enumerate(sections, 1):
        if n in parts:
            number, part = parts[n]
            if n > 1:
                html.append('</section>')
            html.append(f'<section id="part{number}"><header><h2>{number} &ensp; {escape(part)}</h2><a href="#top">Contents</a></header>')
            md.extend(['', f'## {number}. {part}', '', '| Section | Page | Lean entry points |', '| --- | ---: | --- |'])
        html.append(f'<article id="s{n}"><div><h3><a href="Binary43_book.pdf#page={page}">{n}. {escape(title)}</a></h3><small>Page {page}</small></div><ul>')
        links = []
        for i in ids:
            name, j, line = records[i][:3]
            file = data['files'][j]
            rows.writerow([n, page, title, name, file, line, i])
            tag = f'C{j:02d}' if j else 'Root'
            label = '.'.join(name.split('.')[-2:])
            html.append(f'<li><a title="{escape(name)}" href="ProofIndex.html#{i}"><code>{escape(label)}</code></a><small>{tag} &nbsp; {line:,}</small></li>')
            links.append(f'[{tag}, {line}](../{file}#L{line}) '+chr(96)+label+chr(96))
        html.append('</ul></article>')
        if caption:
            links.append(caption)
        md.append(f"| {n}. {title} | {page} | {'<br>'.join(links)} |")
html.append('</section></main></body></html>')
(target/'ReadingMap.html').write_text('\n'.join(html)+'\n')
(target/'Concordance.md').write_text('\n'.join(md)+'\n')
raw = json.dumps(data, ensure_ascii=False, separators=(',', ':'))
# Keep a single offline file without duplicating 16 MiB of Lean in plain text.
packed = base64.b64encode(gzip.compress(raw.encode(), compresslevel=6, mtime=0)).decode()
template = (here/'Index.html.in').read_text()
js = (here/'index.js').read_text()
assert '</script' not in js.lower()
(target/'ProofIndex.html').write_text(template.replace("PROOF_JS", js).replace("PROOF_DATA", packed))
