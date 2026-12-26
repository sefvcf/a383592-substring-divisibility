"""Independent, finite consistency checks for A383592. No external packages.

Pass a local copy of https://oeis.org/A383592/b383592.txt as an optional
argument. With no argument the published table is fetched over HTTPS.
These checks do not enter the Lean proof.
"""
import argparse
import hashlib
import math
from collections import Counter
from pathlib import Path
from urllib.request import urlopen

SOURCE = "https://oeis.org/A383592/b383592.txt"
DIGEST = "84a77212f5623069cd637aec241d2b6449b96dc76d62fe645f49cec7791ccd52"


def check(flag, detail):
    if not flag:
        raise ValueError(detail)


def digits(x, base):
    w = []
    while x:
        x, v = divmod(x, base)
        w.append(v)
    return w[::-1]


def value(w, base):
    n = 0
    for a in w:
        n = n * base + a
    return n


def direct(w, base, n):
    for i in range(len(w)):
        if w[i] == 0:
            continue
        v = 0
        for j in range(i, len(w)):
            v = v * base + w[j]
            if n % v:
                return False
    return True


def three(w, base, n):
    i = next((i for i in range(1, len(w)) if w[i]), None)
    if i is None:
        return (True, True, True)
    return tuple(n % value(part, base) == 0 for part in (w[:i], w[:i+1], w[i:]))


def classified(w, base):
    idx = [i for i, a in enumerate(w) if a]
    if len(idx) != 2:
        return len(idx) == 1
    d = idx[1]
    t = len(w)-1-d
    a, b = w[0], w[d]
    return (a*base**d) % b == 0 and (b*base**t) % (a*base**(d-1)) == 0


def generate(length, base=10):
    out = []
    for a in range(1, base):
        out.append(a * base**(length-1))
        for d in range(1, length):
            t = length-1-d
            for b in range(1, base):
                if (a*base**d) % b == 0 and (b*base**t) % (a*base**(d-1)) == 0:
                    out.append((a * base**d + b) * base**t)
    return sorted(out)


def decimal_count(n):
    if n < 5:
        return [0, 9, 23, 30, 49][n]
    return (31*n - (37 if n%2 else 28))//2


def check_table(path):
    if path:
        raw = path.read_bytes()
    else:
        with urlopen(SOURCE, timeout=40) as response:
            raw = response.read()
    digest = hashlib.sha256(raw).hexdigest()
    print("b-file SHA256", digest)
    if digest != DIGEST:
        print("File bytes differ from the reviewed snapshot. Checking all rows.")
    rows = [tuple(map(int, line.split())) for line in raw.decode("utf-8-sig").splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    expected = []
    for n in range(1, 38):
        vals = generate(n)
        check(len(vals) == decimal_count(n), ("formula", n))
        expected.extend(vals)
    check(len(expected) == len(set(expected)) == 10314, "duplicate or wrong size")
    check(len(rows) == len(expected), ("table length changed", len(rows)))
    for i, (row, x) in enumerate(zip(rows, expected), 1):
        check(row == (i, x), ("row", i, row, x))
        w = digits(x, 10)
        check(direct(w, 10, x) and all(three(w, 10, x)), ("published term", x))
    print("All 10,314 rows match indices and values through 37 digits.")
    print("Each row also passes direct substring division. Last:", rows[-1])


def check_small():
    checked = 0
    for b, lim in [(10,6),(2,14),(3,10),(4,8),(5,7),(7,6),(8,6),(9,5),(11,4),
                   (13,4),(16,4),(25,3),(27,3),(32,3)]:
        counts = Counter()
        for x in range(1, b**lim):
            w = digits(x,b)
            ok = direct(w,b,x)
            check(ok == classified(w,b) == all(three(w,b,x)), ("tests", b, w))
            counts[len(w)] += int(ok)
        checked += b**lim-1
        for length in range(1, lim+1):
            check(counts[length] == len(generate(length,b)), ("enumeration", b, length))
            if b == 10:
                check(counts[length] == decimal_count(length), ("decimal",length))
        print("Direct checks base", b, "through", lim, "digits:", list(counts.values()))
    print("Inputs before separate base-six check:", checked)
    return checked


def check_case_split():
    passed, final = [], []
    for p in [2,5]:
        q = 10//p
        for a in range(1,10):
            for b in range(1,10):
                for d in range(1,4):
                    prefix = a*10**d+b
                    r = prefix
                    while r % 2 == 0:
                        r //= 2
                    while r % 5 == 0:
                        r //= 5
                    check(r == prefix//math.gcd(prefix,10**13), "core part")
                    if (b+1)*r >= a*p**d:
                        continue
                    passed.append((p,a,b,d,r))
                    for Q in range(q, a*p**d//b+1, q):
                        h = a*p**d - b*Q
                        if 0 < h < Q and h % r == 0:
                            final.append((p,q,a,b,d,h,Q))
    print("486 cases ->", len(passed), "candidates (p,a,b,d,R) ->", len(final), "residual case")
    print(passed)
    print("Residual (p,q,a,b,d,h,Q):", final)
    check(len(passed)==9 and final==[(5,2,3,2,1,3,6)], "case split")
    for x, missed in [(32500000,0),(125,1),(13,2)]:
        w = digits(x,10)
        check(three(w,10,x) == tuple(i!=missed for i in range(3)), ("independence",x))
        check(not direct(w,10,x), ("independence direct",x))
    n = 1025000
    w = digits(n,10)
    for i in range(len(w)):
        for j in {i+1,i+2,len(w)}:
            v = value(w[i:j],10)
            check(not v or n % v == 0, ("necessary conditions",v))
    check(n % 102 == 2 and n % 1000 == 0, "near miss")
    print("Three irredundancy witnesses and prior-art counterexample OK.")


def coefficient(b):
    classes = Counter()
    for i in range(1,b):
        r = i
        while math.gcd(r,b) != 1:
            r //= math.gcd(r,b)
        classes[r] += 1
    return sum(k*k for k in classes.values())


def general_checks():
    for p,r in [(2,1),(2,2),(2,3),(2,4),(2,5),(3,1),(3,2),(3,3),(5,1),
                (5,2),(7,1),(7,2),(11,1),(13,1)]:
        b = p**r
        k = (p+1)*(b-1)//(p-1)-2*r
        check(k==coefficient(b), ("coefficient",b))
        for n in range(1,15):
            check(2*len(generate(n,b)) == (n-1)*k+(2+int(n%2==0))*(b-1), ("power",b,n))
    print("14 prime powers, lengths 1 to 14: closed forms agree.")
    for k in [4,5]:
        w = [5,2,3]+[0]*k
        check(direct(w,6,value(w,6)) == (k==5), ("six",k))
    for j in range(1,16):
        x = 16**j-1
        b = 2*x
        w = [1,2,x]+[0]*(4*j+1)
        check(direct(w,b,value(w,b)), ("family",j))
    print("Base 6 example and 15 members of the unbounded family OK.")
    print("K(B) for B = 2,...,40:", [coefficient(b) for b in range(2,41)])


def screen(b):
    m=(b-1).bit_length()
    power=b**(m*m)
    survivors=[]
    trials=0
    for a in range(1,b):
        for c in range(1,b):
            for d in range(1,m):
                if 2**d > c:
                    continue
                A=a*b**d
                r=(A+c)//math.gcd(A+c,power)
                for i in range(1,A//((c+1)*r)+1):
                    trials+=1
                    h=r*i
                    z=(A-h)//c
                    if 0<h<z and A==c*z+h and h*power%z==0:
                        survivors.append((a,c,d,z,h))
    return trials, survivors


def additional_checks(previous):
    for b, expected in [(6,(27,[(5,2,1,12,6)])), (10,(76,[(3,2,1,12,6)])),(12,(148,[]))]:
        result=screen(b)
        check(result==expected, ("arithmetic screen",b,result))
        print("Screen",b,":",result)
    b=6
    counts=Counter()
    for x in range(1,6**8):
        w=digits(x,b)
        expected = classified(w,b) or (len(w)>=8 and w[:3]==[5,2,3] and not any(w[3:]))
        result=direct(w,b,x)
        check(result == expected == all(three(w,b,x)),("six direct",x,w))
        counts[len(w)]+=int(result)
    check(list(counts.values())==[5,13,18,29,35,46,52,64],("six counts",counts))
    print("Base 6 from 1 through 6^8 - 1:", list(counts.values()))
    for n in range(3,31):
        expected=((17*n-10) if n%2==0 else (17*n-15))//2+int(n>=8)
        extra=int(n>=8)
        check(len(generate(n,6))+extra==expected, ("six formula",n))
    w=[9,2,3,7]+[0]*7
    x=value(w,14)
    check(x==2649779250048 and all(three(w,14,x)) and not direct(w,14,x) and x%31==17,"base 14")
    print("Base 14: 9237 followed by 7 zeros passes all three tests but fails 23 (value 31).")
    print("Total inputs checked by direct expansion including base 6:", previous+6**8-1)


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=Path)
    args=parser.parse_args()
    check_table(args.table)
    check_case_split()
    previous=check_small()
    general_checks()
    additional_checks(previous)
    print("PASS. Finite checks only. See the Lean files for the general proofs.")

