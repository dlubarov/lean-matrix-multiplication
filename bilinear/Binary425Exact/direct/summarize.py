"""Collect deterministic counters from replay.sh."""
import re
import sys
from pathlib import Path

d = Path(sys.argv[1])
for line in (d / 'cores').read_text().splitlines():
    if line.startswith('total seeds') or ' visits ' in line:
        print(line)
columns = ['tried', 'sparse', 'screened', 'forms', 'projected', 'single', 'planes',
           'ranktests', 'maxrank']
for branch in ['11', '12', '13', '14', '10-4', '9-4', '9-5']:
    logs = (d / ('d' + branch)).read_text()
    data = {k: int(v) for k, v in re.findall(r'(\w+)=(\d+)', logs)}
    assert data['planes'] == data['ranktests']
    assert data['maxrank'] < 32
    print(branch, *(f'{k}={data[k]}' for k in columns))
    if 'cores' in data:
        print('seeds', data['cores'], 'orientations', data['assignments'],
              'completions', data.get('small', 0) or data.get('visited', 0) or data['tried'])
    else:
        print(logs.splitlines()[0])
    for line in logs.splitlines():
        if line.startswith('exact '):
            print(line)
