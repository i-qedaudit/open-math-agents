import Mathlib

/-! The largest product of one plus each occupancy for a given number of bins and balls. -/
namespace BalancedDigitProducts

def best (k n : ℕ) := (n/k+1)^(k-n%k)*(n/k+2)^(n%k)
def part (k n i : ℕ) := if i<n%k then n/k+1 else n/k

private def ratio (q : ℕ) : ℚ := ((q:ℚ)+2)/((q:ℚ)+1)
private theorem ratio_one (q : ℕ) : 1≤ratio q := by
  unfold ratio; apply (le_div_iff₀ (by positivity)).mpr; linarith
private theorem rising (q x d : ℕ) (h : x+d≤q) :
    ((x:ℚ)+1)*ratio q^d ≤ (x:ℚ)+d+1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hq : (x:ℚ)+d≤q := by exact_mod_cast (show x+d≤q by omega)
    have step : ((x:ℚ)+d+1)*ratio q ≤ (x:ℚ)+d+2 := by
      unfold ratio; rw [← mul_div_assoc]; apply (div_le_iff₀ (by positivity)).mpr; nlinarith
    rw [pow_succ,← mul_assoc]
    have e := (mul_le_mul_of_nonneg_right (ih (by omega)) (by have := ratio_one q; linarith)).trans step
    simpa only [Nat.cast_succ] using (by linarith : ((x:ℚ)+1)*ratio q^d*ratio q≤(x:ℚ)+(d+1)+1)
private theorem falling (q d : ℕ) : (q:ℚ)+d+1 ≤ ((q:ℚ)+1)*ratio q^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step : (q:ℚ)+d+2 ≤ ((q:ℚ)+d+1)*ratio q := by
      unfold ratio; rw [← mul_div_assoc]; apply (le_div_iff₀ (by positivity)).mpr; nlinarith
    rw [pow_succ,← mul_assoc]
    have e := step.trans (mul_le_mul_of_nonneg_right ih (by have := ratio_one q; linarith))
    push_cast; linarith

private theorem tangent (q x : ℕ) : ((x:ℚ)+1)*ratio q^q ≤ ((q:ℚ)+1)*ratio q^x := by
  have p : 0≤ratio q := by have := ratio_one q; linarith
  by_cases h : x≤q
  · have a := rising q x (q-x) (by omega)
    have eq : x+(q-x)=q := by omega
    have cast : (x:ℚ)+(q-x:ℕ)=q := by exact_mod_cast eq
    rw [cast] at a
    have t := mul_le_mul_of_nonneg_right a (pow_nonneg p x)
    rw [mul_assoc,← pow_add,show q-x+x=q by omega] at t
    exact t
  · have a := falling q (x-q)
    have eq : q+(x-q)=x := by omega
    have cast : (q:ℚ)+(x-q:ℕ)=x := by exact_mod_cast eq
    rw [cast] at a
    have t := mul_le_mul_of_nonneg_right a (pow_nonneg p q)
    rw [mul_assoc,← pow_add,show x-q+q=x by omega] at t
    exact t

theorem bound {α : Type*} (s : Finset α) (f : α → ℕ) (n : ℕ) (hk : 0<s.card)
    (cap : ∑ i∈s, f i ≤ n) : (∏ i∈s, (f i+1))≤best s.card n := by
  let k := s.card
  let q := n/k
  let r := n%k
  have hk' : 0<k := hk
  have hr : r≤k := Nat.le_of_lt (Nat.mod_lt _ hk')
  have decomp : q*k+r=n := by simpa [q,r,Nat.mul_comm] using Nat.div_add_mod n k
  have pq : 0<ratio q := by have := ratio_one q; linarith
  have top : (∏ i∈s, (((f i:ℚ)+1)*ratio q^q)) ≤ (∏ i∈s, (((q:ℚ)+1)*ratio q^(f i))) :=
    Finset.prod_le_prod (fun i _ => mul_nonneg (by positivity) (pow_nonneg pq.le _))
      (fun i _ => tangent q (f i))
  simp only [Finset.prod_mul_distrib,Finset.prod_const,← pow_mul,Finset.prod_pow_eq_pow_sum] at top
  have upto := pow_le_pow_right₀ (ratio_one q) cap
  have rhs : (((q:ℚ)+1)^k)*ratio q^n=
      ((((q:ℚ)+1)^(k-r))*(((q:ℚ)+2)^r)) * ratio q^(q*k) := by
    rw [← decomp,pow_add]
    have diff : k-r+r=k := by omega
    nth_rw 1 [← diff]
    rw [pow_add]; unfold ratio; rw [div_pow,div_pow]
    field_simp
  have eq : (∏ i∈s, ((f i:ℚ)+1))*ratio q^(q*k)≤
      ((((q:ℚ)+1)^(k-r))*(((q:ℚ)+2)^r)) * ratio q^(q*k) := by
    rw [← rhs]
    exact top.trans (mul_le_mul_of_nonneg_left upto (by positivity))
  have reduced := le_of_mul_le_mul_right eq (pow_pos pq _)
  unfold best
  exact_mod_cast reduced

theorem parts_sum {k n : ℕ} (hk : 0<k) : ∑ i∈Finset.range k, part k n i=n := by
  let r := n%k
  have hr : r≤k := (Nat.mod_lt _ hk).le
  rw [← Finset.sum_range_add_sum_Ico _ hr]
  have l : ∀ i∈Finset.range r, part k n i=n/k+1 := fun i hi => if_pos (Finset.mem_range.mp hi)
  have h : ∀ i∈Finset.Ico r k, part k n i=n/k := fun i hi => if_neg (Nat.not_lt.mpr (Finset.mem_Ico.mp hi).1)
  rw [Finset.sum_congr rfl l,Finset.sum_congr rfl h]
  simp only [Finset.sum_const,Finset.card_range,Nat.card_Ico,nsmul_eq_mul,Nat.mul_add,Nat.mul_one]
  have e : r+(k-r)=k := by omega
  calc r*(n/k)+r+(k-r)*(n/k) = (r+(k-r))*(n/k)+r := by ring
       _ = n := by rw [e]; exact Nat.div_add_mod n k

theorem parts_prod {k n : ℕ} (hk : 0<k) : ∏ i∈Finset.range k, (part k n i+1)=best k n := by
  let r := n%k
  have hr : r≤k := (Nat.mod_lt _ hk).le
  rw [← Finset.prod_range_mul_prod_Ico _ hr]
  have l : ∀ i∈Finset.range r, part k n i+1=n/k+2 := fun i hi => by rw [part,if_pos (Finset.mem_range.mp hi)]
  have h : ∀ i∈Finset.Ico r k, part k n i+1=n/k+1 := fun i hi => by rw [part,if_neg (Nat.not_lt.mpr (Finset.mem_Ico.mp hi).1)]
  rw [Finset.prod_congr rfl l,Finset.prod_congr rfl h]
  simp [best,r,Nat.mul_comm]

end BalancedDigitProducts
