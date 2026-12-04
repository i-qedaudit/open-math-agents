import LiftRegular

/-! A cycle of every sufficiently large least period, for the ordinary integer map in each odd base. -/
namespace LiftResults
open LiftRegular LiftCore LiftBags LiftOrbit LiftCycle LiftDyadic KaprekarDigits

theorem family (u v h : ℕ) :
    let b := (2*u+1)*power v+1
    let k := h+v+2
    ∃ n : ℕ, 0 < n ∧ (Nat.digits b n).length=(2*u+1)*(2^k+1)+2 ∧
      Function.minimalPeriod (step b) n=k ∧ ∀ j, primitiveProper b ((step b)^[j] n) := by
  let B := power v
  let t := 2*u+1
  let C := t*B
  let x := stage B h 0
  let y := raised B t x
  have hb : 0 < B := by have := power_ge v; dsimp [B]; omega
  have hc : 0 < C := Nat.mul_pos (by dsimp [t]; omega) hb
  have cb : (C:ℤ) = (2*u+1:ℕ)*(B:ℤ) := Nat.cast_mul ..
  obtain ⟨safe,_,period⟩ := cycle v h
  have all (j : ℕ) : ready C ((advance C)^[j] y) := by
    change ready C ((advance C)^[j] (raised B (2*u+1) x))
    rw [cb,raised_orbit (by exact_mod_cast hb) u safe]
    exact raised_ready (by exact_mod_cast hb) (safe j) u
  have least : Function.minimalPeriod (advance C) y=h+v+2 := by
    rw [cb]
    exact (raised_period (by exact_mod_cast hb) u safe).trans period
  have ret : Function.IsPeriodicPt (advance C) (h+v+2) y := least ▸ Function.isPeriodicPt_minimalPeriod _ _
  have sy : ready C y := all 0
  have len : (Nat.digits (C+1) (numeral C y)).length=t*(2^(h+v+2)+1)+2 := by
    rw [numeral_width hc sy,show y=raised B t x from rfl,raised_card,show x=stage B h 0 from rfl,
      stage_card (by omega),product]
  have pos : 0 < numeral C y := by
    by_contra! zero
    rw [show numeral C y=0 by omega] at len
    simp at len
  have proper (j : ℕ) : properCore C ((advance C)^[j] y) := by
    change properCore C ((advance C)^[j] (raised B (2*u+1) x))
    rw [cb,raised_orbit (by exact_mod_cast hb) u safe]
    exact raised_proper hb (safe j).1 (cycle_proper v h j) (2*u)
  exact ⟨numeral C y,pos,len,(numeral_period hc (by omega) ret all).trans least,numeral_proper hc all proper⟩

/-- For b-1=t*2^v with t odd and v positive, every k>v occurs at the displayed width. -/
theorem exact_period {b t v k : ℕ} (hv : 0 < v) (ht : Odd t) (base : b=t*2^v+1) (hk : v < k) :
    ∃ n : ℕ, 0 < n ∧ (Nat.digits b n).length=t*(2^k+1)+2 ∧ Function.minimalPeriod (step b) n=k ∧
      ∀ j, primitiveProper b ((step b)^[j] n) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  obtain ⟨u,rfl⟩ := ht
  have e : (k-(w+2))+w+2=k := by omega
  simpa only [power,e,base] using family u w (k-(w+2))

/-- The set of least periods attained by positive integers is cofinite in every odd base. -/
theorem cofinite (b : ℕ) (hb : 3≤b) (odd : Odd b) :
    ∃ bound : ℕ, ∀ k : ℕ, bound≤k → ∃ n : ℕ, 0 < n ∧ Function.minimalPeriod (step b) n=k := by
  obtain ⟨a,form⟩ := odd
  obtain ⟨v,t,ht,fac⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a≠0)
  have base : b=t*2^(v+1)+1 := by rw [form,fac,pow_succ]; ring
  refine ⟨v+2,fun k hk => ?_⟩
  obtain ⟨n,pos,_,period,_⟩ := exact_period (by omega : 0 < v+1) ht base (by omega : v+1<k)
  exact ⟨n,pos,period⟩

/-- Joseph Myers's conjecture, stated by Kay and Downes-Ward in Section 6 of their odd-bases paper. -/
theorem myers (b : ℕ) (hb : 3≤b) (odd : Odd b) (limit : ℕ) :
    ∃ n : ℕ, 0 < n ∧ limit < Function.minimalPeriod (step b) n := by
  obtain ⟨bound,h⟩ := cofinite b hb odd
  obtain ⟨n,pos,period⟩ := h (bound+limit+1) (by omega)
  exact ⟨n,pos,by omega⟩

end LiftResults
