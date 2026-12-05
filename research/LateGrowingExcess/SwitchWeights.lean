import PairClasses
import Mathlib.Analysis.Real.Sqrt

namespace LateGrowing

open Finset

noncomputable section

theorem weight_factorial {n k t : ℕ} (hk : k≤n) (ht : 2*t≤k) :
    classWeight n k t * t.factorial * (k-2*t).factorial * ((n-t)-(k-2*t)).factorial =
      n.factorial * 2^(k-2*t) := by
  have ha := Nat.choose_mul_factorial_mul_factorial (show t≤n by omega)
  have hb := Nat.choose_mul_factorial_mul_factorial (show k-2*t≤n-t by omega)
  rw [classWeight]
  calc
    _ = (n.choose t * t.factorial) * ((n-t).choose (k-2*t) * (k-2*t).factorial *
          ((n-t)-(k-2*t)).factorial) * 2^(k-2*t) := by ring
    _ = _ := by rw [hb, ha]

theorem weight_as_ratio {n k t : ℕ} (hk : k≤n) (ht : 2*t≤k) :
    (classWeight n k t:ℝ) = (n.factorial:ℝ)*2^(k-2*t) /
      (t.factorial * (k-2*t).factorial * (((n-t)-(k-2*t)).factorial:ℝ)) := by
  apply (eq_div_iff (by positivity)).mpr
  have hx := weight_factorial hk ht
  rw [mul_assoc, mul_assoc] at hx
  simp only [mul_assoc]
  exact_mod_cast (by simpa only [mul_assoc] using hx :
    classWeight n k t * (t.factorial*((k-2*t).factorial*((n-t)-(k-2*t)).factorial))=n.factorial*2^(k-2*t))

/-- Replacing one full and one empty pair by two single pairs. -/
theorem weight_switch {n k t : ℕ} (hk : k≤n) (ht : 2*t≤k) (hp : 0<t) :
    4*(t:ℝ)*((n-t-(k-2*t):ℕ):ℝ)*classWeight n k t =
      (((k-2*t : ℕ):ℝ)+1)*(((k-2*t : ℕ):ℝ)+2)*classWeight n k (t-1) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let j := k-2*(u+1)
  let v := n-u-(k-2*u)
  have hnext : k-2*u = (j+1)+1 := by dsimp [j]; omega
  have hv : n-(u+1)-(k-2*(u+1))=v+1 := by dsimp [v,j]; omega
  simp only [Nat.add_one_sub_one]
  rw [weight_as_ratio hk ht, weight_as_ratio hk (show 2*u≤k by omega)]
  change 4*((u+1:ℕ):ℝ)*((n-(u+1)-j:ℕ):ℝ)*((n.factorial:ℝ)*2^j /
      ((u+1).factorial*j.factorial*(((n-(u+1))-j).factorial:ℝ))) =
      ((j:ℝ)+1)*((j:ℝ)+2)*((n.factorial:ℝ)*2^(k-2*u) /
      (u.factorial*(k-2*u).factorial*(v.factorial:ℝ)))
  change n-(u+1)-j=v+1 at hv
  rw [hv,hnext]
  simp only [Nat.factorial_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, pow_succ]
  field_simp
  ring

def previousWeight (n k t : ℕ) : ℕ := if t=0 then 0 else classWeight n k (t-1)

private theorem switch_root {a b t v j w p : ℝ}
    (ha : 0<a) (hb : 0<b) (ht : 0<t) (hv : t≤v) (hj : 0≤j+2) (hp : 0≤p)
    (hba : b≤a) (hsq : b^2=j+1) (hnear : j+2≤a^2) (hsize : a^2≤4*t)
    (sw : 4*t*v*w=(j+1)*(j+2)*p) : w*a/b ≤ 4*p := by
  have haux : a*b*(j+2) ≤ 16*t*v := by
    calc
      _ ≤ a*a*(a^2) := mul_le_mul (mul_le_mul_of_nonneg_left hba ha.le) hnear hj (by positivity)
      _ = a^2*a^2 := by ring
      _ ≤ (4*t)*(4*t) := mul_le_mul hsize hsize (sq_nonneg _) (by positivity)
      _ ≤ 16*t*v := by nlinarith [mul_le_mul_of_nonneg_left hv ht.le]
  have he : (w*a/b)*(4*t*v) = p*(a*b*(j+2)) := by
    have hb' := hb.ne'
    field_simp
    linear_combination sw - p*(j+2) * hsq
  apply le_of_mul_le_mul_right (a := 4*t*v) _ (mul_pos (by positivity) (lt_of_lt_of_le ht hv))
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left haux hp]

theorem weighted_root_bound {n k t : ℕ} (hk : k≤n) (ht : 2*t≤k) :
    (classWeight n k t:ℝ)*Real.sqrt ((k:ℝ)+1)/Real.sqrt (((k-2*t : ℕ):ℝ)+1) ≤
      2*classWeight n k t+4*previousWeight n k t := by
  let j := k-2*t
  let a := Real.sqrt ((k:ℝ)+1)
  let b := Real.sqrt ((j:ℝ)+1)
  have ha : 0<a := Real.sqrt_pos.mpr (by positivity)
  have hb : 0<b := Real.sqrt_pos.mpr (by positivity)
  have hsa : a^2=(k:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hsb : b^2=(j:ℝ)+1 := Real.sq_sqrt (by positivity)
  by_cases hlarge : k+1≤2*(j+1)
  · have hr : (k:ℝ)+1≤2*((j:ℝ)+1) := by exact_mod_cast hlarge
    have hab : a ≤ 2*b := by
      apply (sq_le_sq₀ ha.le (by positivity)).mp
      nlinarith only [hsa,hsb,hr,Nat.cast_nonneg (α:=ℝ) j]
    change (classWeight n k t:ℝ)*a/b ≤ _
    apply (div_le_iff₀ hb).mpr
    have hh := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (α:=ℝ) (classWeight n k t))
    have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (previousWeight n k t)) hb.le
    linarith only [hh,hn]
  · let v := n-t-j
    have hj : j+2*t=k := by dsimp [j]; omega
    have hh : k+1≤4*t := by omega
    have hpos : 0<t := by omega
    have hv : t≤v := by dsimp [v]; omega
    have hba : b≤a := Real.sqrt_le_sqrt (by exact_mod_cast (show j+1≤k+1 by omega))
    have hx : (classWeight n k t:ℝ)*a/b ≤ 4*classWeight n k (t-1) := by
      apply switch_root (j := (j:ℝ)) (t := (t:ℝ)) (v := (v:ℝ)) ha hb (by exact_mod_cast hpos)
        (by exact_mod_cast hv) (by positivity) (Nat.cast_nonneg _) hba hsb
      · rw [hsa]
        exact_mod_cast (show j+2≤k+1 by omega)
      · rw [hsa]
        exact_mod_cast hh
      · exact weight_switch hk ht hpos
    change (classWeight n k t:ℝ)*a/b ≤ _
    rw [previousWeight, if_neg hpos.ne']
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) (classWeight n k t)]

theorem sum_previous_le (n k : ℕ) :
    (∑ t ∈ range (k/2+1), previousWeight n k t) ≤ ∑ t ∈ range (k/2+1), classWeight n k t := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp [previousWeight]

end

end LateGrowing
