import TreeWeights
import TreeMatching

namespace TreeWronskian.ParentTree

open Equiv Finset
open scoped BigOperators Classical

/-- A true bit starts a new arm, so its edge runs directly from the root. -/
def spiderTree {m : ℕ} (start : Fin m → Bool) : ParentTree m where
  parent i := if start i then 0 else i.castSucc
  before i := by split <;> simp [Fin.lt_def]

theorem spider_truncate {m : ℕ} (start : Fin (m+1) → Bool) :
    (spiderTree start).truncate=spiderTree (fun i : Fin m => start i.castSucc) := by
  have H {A B : ParentTree m} (h : A.parent=B.parent) : A=B := by
    cases A; cases B; congr
  apply H
  funext j
  apply Fin.ext
  simp only [truncate,earlierParent,spiderTree]
  split <;> rfl

theorem spider_last_parent {m : ℕ} (start : Fin (m+1) → Bool) :
    (spiderTree start).earlierParent (Fin.last m)=if start (Fin.last m) then 0 else Fin.last m := by
  apply Fin.ext
  simp only [earlierParent,spiderTree]
  split <;> rfl

/-- Read exponents from right to left. Each derivative contributes its falling
factorial; a prescribed return tests its residual degree for zero. -/
def pinnedWalk (q : ℕ) : {m : ℕ} → (Fin m → Bool) → (Fin (m+1) → ℕ) → ℕ → ℕ
  | 0, _, e, h => if e 0+h=0 then 1 else 0
  | m+1, start, e, h =>
    let b := e (Fin.last (m+1))+h
    let r := b-q
    let next := pinnedWalk q (fun i : Fin m => start i.castSucc) (fun i => e i.castSucc)
    b.descFactorial q *
      (if start (Fin.last m) then (if r=0 then next 0 else 0) else next r)

private def carryDegrees {m : ℕ} (e : Fin (m+1) → ℕ) (d h : ℕ) :=
  movePower (movePower e 0 d) (Fin.last m) h

private theorem last_carry {m : ℕ} (e : Fin (m+2) → ℕ) (d h : ℕ) :
    carryDegrees e d h (Fin.last (m+1))=e (Fin.last (m+1))+h := by
  have hz : Fin.last (m+1)≠0 := by intro he; have hv := congrArg Fin.val he; simp at hv
  simp [carryDegrees,movePower,hz]

private theorem next_carry {m : ℕ} (start : Fin (m+1) → Bool) (e : Fin (m+2) → ℕ) (d h r : ℕ) :
    movePower (fun i => carryDegrees e d h i.castSucc) ((spiderTree start).earlierParent (Fin.last m)) r =
      carryDegrees (fun i : Fin (m+1) => e i.castSucc)
        (if start (Fin.last m) then d+r else d) (if start (Fin.last m) then 0 else r) := by
  funext i
  have hz : i.castSucc=0 ↔ i=0 := by exact ⟨fun he => Fin.ext (congrArg (fun v : Fin (m+2) => v.val) he),fun he => by rw [he]; rfl⟩
  rw [spider_last_parent]
  cases start (Fin.last m) <;> by_cases hi : i=0 <;> by_cases hj : i=Fin.last m <;>
    simp [carryDegrees,movePower,hz,Fin.castSucc_ne_last,hi,hj,Nat.add_assoc]
  split <;> rfl

private theorem falling_carry {m : ℕ} (q : ℕ) (start : Fin m → Bool) (e : Fin (m+1) → ℕ) (d h : ℕ) :
    fallingTree q (spiderTree start) (carryDegrees e d h) = if d=0 then pinnedWalk q start e h else 0 := by
  induction m generalizing d h with
  | zero =>
    by_cases hd : d=0 <;> simp [fallingTree,carryDegrees,movePower,pinnedWalk,hd,Nat.add_eq_zero_iff]
  | succ m ih =>
    rw [fallingTree,last_carry,next_carry,spider_truncate,ih,pinnedWalk]
    cases start (Fin.last m) <;> by_cases hd : d=0 <;>
      by_cases hr : e (Fin.last (m+1))+h-q=0 <;> simp [hd,hr]

theorem falling_pinned {m : ℕ} (q : ℕ) (start : Fin m → Bool) (e : Fin (m+1) → ℕ) :
    fallingTree q (spiderTree start) e=pinnedWalk q start e 0 := by
  have h : carryDegrees e 0 0=e := by funext i; simp [carryDegrees,movePower]
  simpa [h] using falling_carry q start e 0 0

/-- Exact normalization for an arbitrary subset of prescribed intermediate zero degrees. -/
theorem signed_pinned_coefficient {m : ℕ} (q : ℕ) (start : Fin m → Bool) :
    (∑ σ : Perm (Fin (m+1)), (Perm.sign σ : ℤ)*(pinnedWalk q start (fun i => (σ i).val) 0 : ℤ)) =
      (q.factorial : ℤ)^m * (spiderTree start).coefficient ℤ q := by
  simpa only [falling_pinned] using (spiderTree start).signed_tree_weights q

theorem pinned_weight_congruence {m : ℕ} (p a : ℕ) [Fact p.Prime] (ha : a≠0) (hm : m+1=2*p^a)
    (start : Fin m → Bool) :
    (∑ σ : Perm (Fin (m+1)), (Perm.sign σ : ℤ)*(pinnedWalk (p^a) start (fun i => (σ i).val) 0 : ℤ)) /
      (((p^a).factorial : ℤ)^m) ≡ (spiderTree start).imbalance [ZMOD p] := by
  rw [signed_pinned_coefficient,Int.mul_ediv_cancel_left _ (by positivity)]
  exact (spiderTree start).prime_power_imbalance p a ha hm

end TreeWronskian.ParentTree
