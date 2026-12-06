"""Summarise the q = 81 lifts: for each of the 314 classes, the last recorded status in the given logs.
usage: summarize_lifts.py log1 [log2 ...]"""
import sys, json, statistics
final, seen = {}, {}
for fn in sys.argv[1:]:
    for line in open(fn):
        try:
            d = json.loads(line)
        except ValueError:
            continue
        if "idx" in d:
            seen.setdefault(d["idx"], []).append((d["status"], d["t"], fn))
            final[d["idx"]] = (d["status"], d["t"])
ts = [t for s, t in final.values()]
print(f"classes recorded: {len(final)}; missing: {[i for i in range(314) if i not in final]}")
print(f"final statuses: { {s: sum(1 for v in final.values() if v[0] == s) for s in {v[0] for v in final.values()}} }")
print(f"time per class (s): median {statistics.median(ts):.2f}, max {max(ts):.1f}, under 10 s: {sum(t < 10 for t in ts)}, total {sum(ts) / 3600:.2f} h")
rer = {i: v for i, v in seen.items() if len(v) > 1}
if rer:
    print("classes run more than once:", {i: [(s, t) for s, t, _ in v] for i, v in rer.items()})
