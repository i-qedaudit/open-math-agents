import Mathlib

/-! Composition of checked orbit segments and minimality from a unique marked phase. -/
namespace MarkedPeriodicWalk

variable {α : Type*} {f : α → α} {P : ℕ → α → Prop}

/-- Iterate for n steps, checking the predicate at the initial time and before every step. -/
def Walk (f : α → α) (P : ℕ → α → Prop) (a n : ℕ) (x y : α) : Prop :=
  f^[n] x=y ∧ ∀ i : ℕ, i<n → P (a+i) (f^[i] x)

theorem one {a : ℕ} {x y : α} (next : f x=y) (atStart : P a x) : Walk f P a 1 x y := by
  refine ⟨by simpa using next,?_⟩
  intro i hi
  have e : i=0 := by omega
  simpa [e] using atStart

theorem join {a k b l n : ℕ} {x y z : α} (first : Walk f P a k x y) (second : Walk f P b l y z)
    (time : a+k=b) (length : k+l=n) : Walk f P a n x z := by
  subst b n
  refine ⟨?_,?_⟩
  · rw [Nat.add_comm,Function.iterate_add_apply,first.1,second.1]
  intro i hi
  by_cases early : i<k
  · exact first.2 i early
  · have ind : i=(i-k)+k := by omega
    rw [show a+i=(a+k)+(i-k) by omega]
    conv in f^[i] x => rw [ind,Function.iterate_add_apply,first.1]
    exact second.2 (i-k) (by omega)

theorem marked_period {x : α} {K m : ℕ} (ret : Function.IsPeriodicPt f K x) (mark : m<K)
    (Q : α → Prop) (unique : ∀ i, Q (f^[i] x) ↔ i%K=m) : Function.minimalPeriod f x=K := by
  let d := Function.minimalPeriod f x
  have pos : 0<d := ret.minimalPeriod_pos (by omega)
  have le : d≤K := ret.minimalPeriod_le (by omega)
  have atMark := (unique m).2 (Nat.mod_eq_of_lt mark)
  have back : f^[m+d] x=f^[m] x := Function.iterate_add_minimalPeriod_eq
  have e : (m+d)%K=m := (unique (m+d)).1 (back.symm ▸ atMark)
  change d=K
  by_contra! ne
  by_cases wrap : m+d<K
  · rw [Nat.mod_eq_of_lt wrap] at e
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
    omega

end MarkedPeriodicWalk
