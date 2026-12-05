"""Check exact reflection symmetry of falling-factorial weights and all small pinned sums."""
from itertools import product
from math import comb, perm
from pathlib import Path
import sys

def weight(q,word,start):
    height=start
    value=1
    for e in word:
        exponent=height+e
        if exponent<q:
            return 0,None
        value*=perm(exponent,q)
        height=exponent-q
    return value,height

def local_checks():
    total=0
    for q in range(1,5):
        for n in range(5):
            for word in product(range(1,2*q),repeat=n):
                reversed_word=tuple(2*q-e for e in reversed(word))
                for start in range(q+1):
                    f,end=weight(q,word,start)
                    if f:
                        g,b=weight(q,reversed_word,end)
                        assert b==start and f*perm(q+start,q)==g*perm(q+end,q)
                    total+=1
    return total

def main():
    base = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/"TreeWronskian"
    sys.path.insert(0,str(base.resolve()))
    from check_weighted import all_joint_pins
    count=vanish=0
    for q in range(1,10):
        m=2*q-1
        for mask,value in enumerate(all_joint_pins(q)):
            positions=[0,*(j for j in range(1,m) if mask & (1<<(j-1))),m]
            odd=sum((b-a)%2 for a,b in zip(positions,positions[1:]))
            count+=1
            if comb(odd,2)%2:
                assert value==0,(q,positions,value)
                vanish+=1
    print(f"Exact zero in all {vanish} reflection-odd pin sets among {count} cut sets at orders 1 through 9.")
    print(f"Detailed balance checked in {local_checks()} short words and starting heights.")
if __name__=="__main__":
    main()
