#!/usr/bin/env python3
"""Join horned-profile + pellet-rs gate verdicts (examples/profile_compare.rs) with Pellet's
(gold-standard/run_profiles.sh) and print the disagreements. Both TSVs are under corpus/data/gold-standard/profiles/.
Usage: gold-standard/compare_profiles.py   (prints a summary, then one line per disagreement)"""
import os, sys, collections
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'corpus', 'data', 'gold-standard', 'profiles')
H = {}
for l in open(os.path.join(D, 'horned_gate.tsv')):
    f = l.rstrip('\n').split('\t')
    H[f[0]] = f
P = {}
for root, _, files in os.walk(D):
    for n in files:
        if n.endswith('.tsv') and n not in ('horned_gate.tsv', 'failures.tsv'):
            p = os.path.join(root, n)
            id = os.path.relpath(p, D)[:-4]
            P[id] = open(p).read().rstrip('\n').split('\t')
b = lambda s: 1 if s == 'true' else 0
rows = collections.defaultdict(list)
cnt = collections.Counter()
for id, h in sorted(H.items()):
    kind = id.split('/')[0]
    if id not in P or h[1] == 'fail':
        cnt[(kind, 'no verdict from ' + ('pellet' if id not in P else 'horned load'))] += 1
        continue
    pel, expr, oel, oql, orl, odl = P[id][:6]
    flags, oviol = (P[id] + ['', ''])[6:8]
    hdl, hel, hql, hrl, gate = int(h[2]), int(h[3]), int(h[4]), int(h[5]), int(h[6])
    pel = b(pel)
    cnt[(kind, 'compared')] += 1
    for name, hv, pv in (('EL', hel, b(oel)), ('QL', hql, b(oql)), ('RL', hrl, b(orl)), ('DL', hdl, b(odl))):
        if hv != pv:
            rows['horned %s vs OWLAPI %s' % (name, name)].append((id, h[1], 'horned=%d owlapi=%d' % (hv, pv), expr, 'horned: ' + (h[8] if name == 'EL' else h[9])[:110], 'owlapi: ' + oviol[:110]))
    if hel != pel:
        rows['horned EL vs Pellet isEL'].append((id, h[1], 'horned=%d pellet=%d' % (hel, pel), expr, 'non-EL flags: ' + flags))
    if gate != pel:
        rows['gate vs Pellet isEL'].append((id, h[1], 'gate=%d pellet=%d' % (gate, pel), expr + ' | ' + h[7][:120]))
for k, v in sorted(cnt.items()):
    print('count', k, v)
for k, v in sorted(rows.items()):
    print('\n##', k, len(v))
    for r in v:
        print('\t'.join(r))
