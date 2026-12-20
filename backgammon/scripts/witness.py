"""Translate Python's proposed witness into a kernel-checkable Lean input."""
from money import PREFIX
from rules import START
from query import active
print('''-- Generated from src/money.py by scripts/witness.py.
import DoubleSix.Rules
namespace DoubleSix.Money
open Rules

def start : Side :=''', list(active(START[0])))
print('def prefixRolls : List ((Nat × Nat) × Path) := [')
for i,r in enumerate(PREFIX):
    dice = tuple(p[0] for p in r) if len(r)==2 else (1,2)
    print(f'  ({dice},{r})'+(',' if i+1<len(PREFIX) else ''))
print(']\nend DoubleSix.Money')
