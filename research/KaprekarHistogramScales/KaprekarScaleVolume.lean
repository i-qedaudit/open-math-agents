import KaprekarSlotCounts

/-! A quantitative loss estimate when every occupancy is bounded below. -/
namespace KaprekarScaleVolume

private theorem telescope (r a u : ℕ) :
    (a+u+r+1).choose (r+1)≤(a+r+1).choose (r+1)+u*(a+u+r).choose r := by
  induction u with
  | zero => simp
  | succ u ih =>
    have mono := Nat.choose_le_choose r (show a+u+r≤a+u+r+1 by omega)
    have prod := Nat.mul_le_mul_left u mono
    rw [show a+(u+1)+r+1=a+u+r+1+1 by omega,Nat.choose_succ_succ,
      show a+(u+1)+r=a+u+r+1 by omega,Nat.succ_mul]
    simp only [Nat.succ_eq_add_one] at *
    omega

theorem missing {r n u : ℕ} (hr : 0<r) (fit : u≤n) :
    ((n+r).choose r-(n-u+r).choose r)*(n+r)≤u*r*(n+r).choose r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have bd := telescope k (n-u) u
  rw [Nat.sub_add_cancel fit] at bd
  have diff : (n+(k+1)).choose (k+1)-(n-u+(k+1)).choose (k+1)≤u*(n+k).choose k := by
    simpa only [Nat.add_assoc] using (Nat.sub_le_iff_le_add'.mpr bd)
  have id := Nat.add_one_mul_choose_eq (n+k) k
  calc _ ≤ u*(n+k).choose k*(n+(k+1)) := Nat.mul_le_mul_right _ diff
       _ = u*((n+k+1)*(n+k).choose k) := by ring
       _ = u*((n+k+1).choose (k+1)*(k+1)) := by rw [id]
       _ = _ := by simp only [Nat.succ_eq_add_one,Nat.add_assoc]; ac_rfl

def lost (r n u : ℕ) : ℚ :=
  (((n+r).choose r-(n-u+r).choose r:ℕ):ℚ)/((n+r).choose r:ℚ)

theorem fraction {r n u : ℕ} (hr : 0<r) (fit : u≤n) :
    lost r n u≤(u:ℚ)*r/(n+r:ℕ) := by
  have positive := Nat.choose_pos (by omega : r≤n+r)
  unfold lost
  apply (div_le_div_iff₀ (by exact_mod_cast positive) (by positivity)).mpr
  exact_mod_cast missing hr fit

end KaprekarScaleVolume
