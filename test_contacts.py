"""Independent finite checks for Section 8. No graph search is a premise of the proof."""
from itertools import product

def check_blocks():
    # For fixed m, L, q, s the following choices maximize the permitted
    # density parameter and minimize the circumference. No upper bound on d
    # has to be assumed for this finite range of the four remaining inputs.
    n = 0
    for m in range(2, 41):
        for L in range(2, m + 1):
            twice_e = min(m * (m+1), 2*m + L*(m-1))
            for s in range(1, 51):
                for q in range(1, s+1):
                    if q == 1:
                        b = m if s == 1 else s
                        c = max(2*s, 2*(L+2))
                    else:
                        b = q*m if q==s else (q-1)*m+1+s-q
                        c = 2*s+q*L
                    d = (twice_e + 2*b - 1)//m
                    if q == 1:
                        if s>1:
                            # A vertex with no contacts has degree <= m.
                            d = min(d, 2*m-1)
                        assert c>=2*d-2
                    elif c<2*d-2:
                        assert q==s and L+2*q<=d<=L+2*q+1
                        slack = 2*d-3-c
                        assert slack < L+2   # no new site via the root
                        assert slack < 4     # an outside path of length 3
                        if slack >= 2:       # an outside path of length 2
                            assert d//2 > q  # too few sites for a leaf
                        # Z=T. The two auxiliary poles force this minimum.
                        assert q*(d-2*q+3) >= 2*d-2
                        # Endpoint d0 of the feasible interval for d.
                        d0 = (c+4)//2
                        assert q*(d0-2*q+3) >= 2*d0-2
                    n += 1
    return n

def check_contacts():
    # 1 and 2 are exclusive contacts, 3 represents membership in both.
    n = 0
    for u in range(2,11):
        for w in product((1,2,3),repeat=u):
            a, b = sum(1 for x in w if x & 1), sum(1 for x in w if x & 2)
            if min(a,b)==0:
                continue
            free = sum(x==y and x!=3 for x,y in zip(w,w[1:]+w[:1]))
            c_edge = 2*free+3*(u-free)
            c_leaves = 2*free+4*(u-free)
            assert c_leaves >= 2*(a+b)
            if a+b>=3:
                assert c_edge >= 3*((a+b+1)//2), (w,c_edge)
            n += 1
    return n

def check_examples():
    # Maximize edges in induced subsets with j clique / small-side
    # vertices and z others, in both exact sharpness constructions.
    n = 0
    for a in range(5,41):
        d = 2*a-1
        N = d*(a-1)
        assert 2*a*N == d*(a+N-1)
        assert 2*a < min(2*d-6, 3*a)
        for j in range(a+1):
            for z in range(N+1):
                if 2 <= j+z < a+N:
                    assert 2*j*z < d*(j+z-1)
                    n += 1
        if a<7:
            continue
        d = 2*a
        N = a*(a-1)//2
        assert 3*a < 2*d-6
        assert a*(a-1) + 4*a*N + 2*N == d*(a+2*N-1)
        for j in range(a+1):
            for z in range(2*N+1):
                if 2 <= j+z < a+2*N:
                    assert j*(j-1)+2*j*z+2*(z//2) < d*(j+z-1)
                    n += 1
    return n

def check_thresholds():
    # j clique vertices, z outside vertices. Use as many whole
    # components as possible to maximize the induced edge count.
    n = 0
    for q in range(2,51):
        d = 2*q+1
        M = (q*q+1)//3
        assert 4*q == 2*d-2
        for j in range(q+1):
            for z in range(3*M+1):
                if j+z < 2:
                    continue
                ee = j*(j-1)+2*j*z + 6*(z//3) + (2 if z%3==2 else 0)
                assert (ee >= d*(j+z-1)) == (j==q and z==3*M)
                n += 1
    for j in range(14):
        for z in range(73):
            if j+z<2:
                continue
            ee = j*(j-1)+2*j*z+2*(z//2)
            assert (ee>=25*(j+z-1)) == (j==13 and z==72)
            n += 1
    return n

def check_cut():
    n = 0
    for s in range(2,100):
        for i,j in product(range(s), repeat=2):
            if i+j<=s:
                assert 2*(i+j)-bool(i)-bool(j)<=2*s-2
                n += 1
    return n

def check_parameters():
    k = 4000
    h = (k+123)//152
    d = h-2
    assert (h,d,(4*h-3)//3+1,2*d-2,3*((d+1)//2)) == (27,25,36,48,39)
    j=(k+11)//8
    assert 2*(j+2)*(k+1-j)-k-2==3516998
    print("example k=4000, h=27, d=25, c>=36, matching if c<48, independent if c<39")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without optimization.")
    print("block inequalities", check_blocks())
    print("cyclic contact patterns", check_contacts())
    print("proper subset counts for extremal examples", check_examples())
    print("two-pole incidence inequalities", check_cut())
    print("threshold subset counts", check_thresholds())
    check_parameters()
    print("PASS")

