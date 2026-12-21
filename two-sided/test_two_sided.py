"""Reproduce selected checks for TwoSided.md using standard Python 3.10+.

These tests do not search for counterexamples to the full conjecture.
"""
from itertools import product
from collections import Counter

counts = Counter()


def edges(p):
    return {tuple(sorted(pair)) for pair in zip(p, p[1:])}


def contact_examples():
    # Extra edges not incident to the first vertex are never used.
    for n in range(1, 15):
        for bits in range(1 << max(0, n - 2)):
            neighbors = [i for i in range(1, n)
                         if i == 1 or (bits >> (i - 2)) & 1]
            graph = edges(range(n)) | {(0, v) for v in neighbors}
            for j in range(n):
                i = next((v for v in neighbors if v > j), n)
                path = list(range(j, -1, -1)) + list(range(i, n))
                assert path[0] == j and path[-1] in (0, n - 1)
                assert len(set(path)) == len(path) >= len(neighbors) + 1
                assert edges(path) <= graph
                # The indexed Lean proof can jump to the (j+1)-st neighbor.
                qpath = list(range(j, -1, -1))
                if j < len(neighbors):
                    qpath += list(range(neighbors[j], n))
                assert len(set(qpath)) == len(qpath) >= len(neighbors)+1
                assert edges(qpath) <= graph and qpath[-1] in (0, n-1)
                counts["contact"] += 1
    # Find a smallest failure if the first end is prescribed.
    from itertools import permutations
    seen = False
    for n in range(3, 7):
        for bits in range(1 << (n-2)):
            graph = edges(range(n)) | {(0, i) for i in range(2, n)
                                       if (bits >> (i-2)) & 1}
            m = sum(0 in edge for edge in graph)
            for j in range(1, n-1):
                if not any(edges([j, *p, 0]) <= graph
                           for d in range(m-1, n-1)
                           for p in permutations([v for v in range(n) if v not in (0,j)], d)):
                    print("Failure with the first end prescribed", n, sorted(graph), j, m)
                    seen = True
                    break
            if seen:
                break
        if seen:
            break
    assert seen


def check_splices():
    # For a selected run the complement cycle has all sites. Use 0..q-1
    # as the original path. Compress any stretch between consecutive marked
    # sites other than the two runs. Empty middle stretches are allowed.
    for D in range(1, 10):
        for pre, mid, post in product(range(1, 4), range(3), range(1, 4)):
            s, t = pre, pre + D + 1
            S, T = t + mid, t + mid + D + 1
            q = T + post + 1
            a, b = 0, q-1
            left, right = list(range(s+1, t)), list(range(S+1, T))
            all_v = set(range(q))
            jumps = {(min(u,v),max(u,v)) for u in (a,b) for v in (s,t,S,T)}
            graph = edges(range(q)) | jumps
            for u, v in ((s,t), (S,T)):
                comp = list(range(0,u+1)) + list(range(b,v-1,-1))
                assert len(set(comp)) == len(comp) == q-D
                assert edges(comp+[a]) <= graph
                expose1 = list(range(u+1,b+1)) + list(range(u,-1,-1))
                expose2 = list(range(v-1,-1,-1)) + list(range(v,b+1))
                for path in (expose1, expose2):
                    assert len(path) == q and set(path) == all_v
                    assert set(path[:D]) == set(range(u+1,v))
                    assert edges(path) <= graph
                    counts["tip"] += 1
            for x,y in product(left,right):
                if t-1-x + T-1-y <= D-1:
                    i,j,u,v,order = x,y,t,T,list(range(q))
                else:
                    i,j,u,v,order = q-1-y,q-1-x,q-1-S,q-1-s,list(reversed(range(q)))
                cross = [x, q, y]
                cycle = order[:i+1] + [q] + order[u:j+1][::-1] + order[v:][::-1]
                assert len(cycle) == len(set(cycle))
                assert {s,t,S,T} <= set(cycle)
                assert len(all_v-set(cycle)) <= D-1
                assert edges(cycle+cycle[:1]) <= graph | edges(cross)
                counts["collision"] += 1


def arithmetic():
    for h in range(2, 401):
        k = max(13, (26*h-22+4)//5)
        for delta in range(1, h):
            B = h-1-delta
            N = k-delta+1
            assert 5*N >= 26*B+30+21*(delta-1)
            assert N > 2+2*(B+h//2+B//2) and N > 4*B+8
            assert 2*(N-2-3*B) > 2+3*B
            assert (h+1)*B//h <= B
            Dmin = h - ((h+1)*B)//N
            assert 5*Dmin >= 4*h
            assert Dmin+N+2*delta+1-6*B > 0
            counts["budget"] += 1
            side_k = max(13, (13*h-12+1)//2)
            SN = side_k-delta+1
            assert 2*SN >= 13*B+14+11*(delta-1)
            assert SN > 2+4*(B+h//2) and SN > 4*B+8
            assert 2*(SN-2-3*B)>2+3*B
            counts["one-side budget"] += 1
    for B in range(0, 2501):
        h = B+2
        for M in range((22*B+14)//15, 2*B+1):
            f = (26*B+20+4)//5-2*M
            assert f > B
            assert f*(h+1-2*B+M) > B*(h+1)
            counts["product"] += 1
        for M in range((13*B+7)//8, 2*B+1):
            f = (13*B+10+1)//2-2*M
            assert f > 2*B
            assert f*(h+1-2*B+M) > 2*B*(h+1)
            counts["one-side product"] += 1
    for k in (13, 17, 30, 50, 100, 500, 1000, 4000):
        r = (5*k+22)//26
        u = (k+11)//8
        bound = lambda q: 2*(q+2)*(k+1-q)-k-2
        print("k, earlier bound, r, new bound, each exterior", k, bound(u), r, bound(r), 1+(2*k+12)//13)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    contact_examples()
    check_splices()
    arithmetic()
    print("PASS", dict(counts))
