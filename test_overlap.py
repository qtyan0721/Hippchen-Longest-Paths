"""Checks the integer counts in MinimumOverlap.md for 5 <= a <= 48."""
def check():
    views = subsets = 0
    for a in range(5,49):
        d = 2*a-1
        for second in (0,1):
            D = (a-1)**2
            z = (D+1)//2 if second else D
            for j in range(a+1):
                for w in range(z+1):
                    if j+w < 2:
                        continue
                    ee = j*(j-1)+2*j*w+2*second*(w//2)
                    assert (ee >= d*(j+w-1)) == (j==a and w==z)
                    if j==a and w==z:
                        assert ee == d*(j+w-1)
                    subsets += 1
            for c in (range(3*a,4*a-4) if second else range(2*a,3*a)):
                if second:
                    outside = [2]*(z//2)+[1]*(z%2)
                    extra = [3]*(c-3*a)+[2]*(4*a-c)
                else:
                    outside = [1]*z
                    extra = [2]*(c-2*a)+[1]*(3*a-c)
                assert len(extra)==a and sum(extra)+a==c
                assert sum(sorted(extra+outside,reverse=True)[:a])+a==c
                views += 1
    print("size pairs checked",subsets)
    print("attained cycle lengths across all parameters",views)
    print("PASS")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    check()
