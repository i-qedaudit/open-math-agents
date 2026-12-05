"""Run the C++ verifier at all required orders with up to four parallel processes."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import subprocess
import VerifyYoung

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('d', type=int, nargs='+')
parser.add_argument('--jobs', type=int, default=3)
parser.add_argument('--binary', type=Path, default=root/'verify-young')
args = parser.parse_args()
aux = VerifyYoung.check_constants()
orders = sorted({d*q for d in args.d for q in aux})
def run(n):
    r = subprocess.run([str(args.binary.resolve()), str(n)], text=True, capture_output=True)
    if r.returncode:
        raise RuntimeError(r.stderr)
    return r.stdout.strip()
with ThreadPoolExecutor(args.jobs) as pool:
    for result in pool.map(run, orders):
        print(result, flush=True)
print('PASS', len(orders), 'orders for base factors', args.d)
