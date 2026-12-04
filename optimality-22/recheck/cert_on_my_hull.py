"""Run the author's lower-bound certificate (their lower.py, unchanged) on the hull found by MY search.
usage: cert_on_my_hull.py /path/to/their/n22_certificate refine_13_11405.json"""
import sys, json
sys.path.insert(0, sys.argv[1])
import lower
mine = json.load(open(sys.argv[2])); A = mine["A (r1<r2)"]; B = mine["B (r1>r2)"]; refl = lower.refl
assert [B["lo"][refl[i]] for i in range(9)] == A["lo"] and [B["hi"][refl[i]] for i in range(9)] == A["hi"], "my two hulls are not mirror images"
G = A["grid"]
inside = all(a * lower.G <= l * G and u * G <= b * lower.G for a, b, l, u in zip(A["lo"], A["hi"], lower.lo, lower.hi))
print("my two hulls are exact mirror images: True;  their hull lies inside mine:", inside)
lower.lo, lower.hi, lower.G = A["lo"], A["hi"], G
ok = lower.run("5.43971895907221345548572088220456245009053985410225")
print("lower-bound certificate on my hull:", "PASSED" if ok else "FAILED")
