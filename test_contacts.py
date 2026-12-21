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
                        b = q*m+s-q
                        c = 2*s+q*L
                    d = (twice_e + 2*b - 1)//m
                    assert c >= 2*d-6, (m,L,s,q,c,d)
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
    assert (h,d,(4*h-3)//3+1,2*d-6,3*((d+1)//2)) == (27,25,36,44,39)
    j=(k+11)//8
    assert 2*(j+2)*(k+1-j)-k-2==3516998
    print("example k=4000, h=27, d=25, c>=36, matching if c<44, independent if c<39")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without optimization.")
    print("block inequalities", check_blocks())
    print("cyclic contact patterns", check_contacts())
    print("proper subset counts for extremal examples", check_examples())
    print("two-pole incidence inequalities", check_cut())
    check_parameters()
    print("PASS")

