"""Find the best packing of n unit circles we can, compare it with the published record, and save it.

Usage:  python sweep.py n [random starts] [seed]
Writes packings/NN.json: the arrangement, which circles touch, and the radius to 50 digits.
Published records are from Packomania (www.packomania.com/cci, page dated 30 Nov 2026).
"""
import sys

import mpmath as mp

import packlib

PUBLISHED = {19: "4.8637033051", 20: "5.1223207370", 21: "5.2523174750", 22: "5.4397189591", 23: "5.5452042226",
             24: "5.6516610918", 25: "5.7528243309", 26: "5.8281765369", 27: "5.9063978474", 28: "6.0149380974",
             29: "6.1385979040", 30: "6.1977410709", 15: "4.5213569647", 16: "4.6154255948", 17: "4.7920337483",
             18: "4.8637033051"}

n = int(sys.argv[1])
starts = int(sys.argv[2]) if len(sys.argv) > 2 else 400
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 2026
state = packlib.contacts(packlib.search(n, starts, seed))
fixed, unknowns, eq_wall, eq_touch = packlib.system(state)
R, centres, left = packlib.sharpen(state, 50)
state["R50"] = mp.nstr(R, 50)
state["leftover"] = mp.nstr(left, 5)
state["equations"], state["unknowns"] = len(eq_wall) + len(eq_touch), len(unknowns)
state["published"] = PUBLISHED.get(n)
diff = float(R - mp.mpf(PUBLISHED[n])) if n in PUBLISHED else None
state["minus_published"] = diff
packlib.save(state, f"packings/{n:02d}_seed{seed}.json")
print(f"n={n} seed={seed}: R={mp.nstr(R, 20)} published={PUBLISHED.get(n)} difference={diff:.2e} "
      f"hits={state['levels'][0][1]}/{starts} equations={state['equations']} unknowns={state['unknowns']} "
      f"loose={len(state['loose'])} leftover={state['leftover']}", flush=True)
