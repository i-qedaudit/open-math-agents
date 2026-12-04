import NineFixedShape

/-! Pair the two ends of a symmetric digit histogram by merging their three internal cuts. -/
namespace NineFixedRuns
open LiftCore LiftBags NinePairs NineTable

set_option maxHeartbeats 2400000

/-- A true cut begins the next low digit. A false cut begins the next high digit. -/
private def bands (lo hi : ℤ) (start stop : ℕ) : List (Bool × ℕ) → List Band
  | [] => [⟨lo, hi, stop-start⟩]
  | (low, pos)::rest =>
    ⟨lo, hi, pos-start⟩ :: if low then bands (lo+1) hi pos stop rest else bands lo (hi-1) pos stop rest

private def digitsOf (x : Bag) :=
  (x.count 1,x.count 2,x.count 3,x.count 4,x.count 8)

private theorem counts_profile (p q r s c : ℕ) :
    digitsOf (profile p q r s c)=(p,q,r,s,c) := by
  simp [digitsOf,profile,Multiset.count_nsmul]

private theorem by_bands {p q r s c : ℕ} (fixedCore : advance 8 (profile p q r s c)=profile p q r s c)
    (rs : List Band) (ok : nested 4 1 8 rs) (one : (1:ℤ)∈gaps rs)
    (src : input rs 4 (s-c)=profile p q r s c)
    (arith : digitsOf (result rs (s-c))=(p,q,r,s,c) → p=2*c ∧ q=2*c ∧ r=2*c ∧ s=2*c) :
    p=2*c ∧ q=2*c ∧ r=2*c ∧ s=2*c := by
  have eq := (transition rs 4 (s-c) ok one src rfl).2.symm.trans fixedCore
  exact arith ((congrArg digitsOf eq).trans (counts_profile ..))

local macro "check_chart" stop:term " using " cs:term : tactic => `(tactic| (
  apply by_bands ‹_› (bands 1 8 0 ($stop) $cs)
  · norm_num [bands,nested]
  · norm_num [bands,gaps] <;> omega
  · apply Multiset.ext.mpr
    intro d
    have cases : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ (d≠1 ∧ d≠2 ∧ d≠3 ∧ d≠4 ∧ d≠5 ∧ d≠6 ∧ d≠7 ∧ d≠8) := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ <;>
      norm_num [bands,input,counts,inPair,profile,Multiset.count_nsmul,Multiset.count_singleton, *] <;> omega
  · intro eq
    norm_num [digitsOf,result,counts,outPair,bands,Multiset.count_nsmul] at eq
    omega))

-- Merge the low cuts p,p+q,p+q+r with the high cuts c,c+p,c+p+q.
-- Equal cuts give an intervening band of zero length.
local syntax "merge_cuts " term " done" "[" term,* "]" "low" "[" term,* "]" "high" "[" term,* "]" : tactic
open Lean in
local macro_rules
  | `(tactic| merge_cuts $stop done[$ps,*] low[$ls,*] high[$hs,*]) => do
    let pre := ps.getElems
    let leftCuts := ls.getElems
    let rightCuts := hs.getElems
    let takeLow (l : TSyntax `term) := do
      let acc := pre.push (← `(term| (true,$l)))
      let rest := leftCuts.extract 1 leftCuts.size
      `(tactic| merge_cuts $stop done[$acc,*] low[$rest,*] high[$rightCuts,*])
    let takeHigh (h : TSyntax `term) := do
      let acc := pre.push (← `(term| (false,$h)))
      let rest := rightCuts.extract 1 rightCuts.size
      `(tactic| merge_cuts $stop done[$acc,*] low[$leftCuts,*] high[$rest,*])
    match leftCuts[0]?, rightCuts[0]? with
    | none, none => `(tactic| check_chart $stop using [$pre,*])
    | some l, none => takeLow l
    | none, some h => takeHigh h
    | some l, some h => do
      let a : TSyntax `tactic := ⟨← takeLow l⟩
      let b : TSyntax `tactic := ⟨← takeHigh h⟩
      `(tactic| (
        by_cases order : $l ≤ $h
        · first | omega | $a:tactic
        · first | omega | $b:tactic))

theorem classify_runs {p q r s c : ℕ} (hp : 0<p) (hq : 0<q) (hr : 0<r) (hc : 0<c)
    (hs : 2*c ≤ s) (fix : advance 8 (profile p q r s c)=profile p q r s c) :
    p=2*c ∧ q=2*c ∧ r=2*c ∧ s=2*c := by
  merge_cuts (p+q+r+c) done[] low[p,p+q,p+q+r] high[c,c+p,c+p+q]

end NineFixedRuns
