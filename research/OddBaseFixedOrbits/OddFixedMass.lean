import FixedSubgroup

/-! A stationary signed difference of two digit multisets has invariant surplus and deficit. -/
namespace OddFixedMass
open LiftCore LiftBags LiftFamily LiftDyadic FixedTransport FixedSubgroup

def balanced (f : ℤ → ℤ) (e u : Bag) := e.map f+u=e+u.map f

theorem surplus {f : ℤ → ℤ} {e u : Bag} (h : balanced f e u) : (e-u).map f=e-u := by
  have trade : e+(u-e)=u+(e-u) := by
    apply Multiset.ext.mpr
    intro d
    simp only [Multiset.count_add,Multiset.count_sub]
    omega
  have moved := congrArg (Multiset.map f) trade
  simp only [Multiset.map_add] at moved
  have le : e-u ≤ (e-u).map f := by
    apply Multiset.le_iff_count.mpr
    intro d
    have b := congrArg (Multiset.count d) h
    have g := congrArg (Multiset.count d) moved
    simp only [Multiset.count_add,Multiset.count_sub] at b g ⊢
    omega
  exact (Multiset.eq_of_le_of_card_le le (by simp)).symm

theorem deficit {f : ℤ → ℤ} {e u : Bag} (h : balanced f e u) : (u-e).map f=u-e := by
  apply surplus
  change u.map f+e=u+e.map f
  simpa only [add_comm] using h.symm

theorem signed_parts {f : ℤ → ℤ} {offset e u : Bag} :
    balanced f (offset+e) (offset+u) ↔ balanced f e u := by
  unfold balanced
  simp only [Multiset.map_add]
  constructor
  · intro h
    apply Multiset.ext.mpr
    intro d
    have eq := congrArg (Multiset.count d) h
    simp only [Multiset.count_add] at eq ⊢
    omega
  · intro h
    apply Multiset.ext.mpr
    intro d
    have eq := congrArg (Multiset.count d) h
    simp only [Multiset.count_add] at eq ⊢
    omega

theorem support {v t : ℕ} (ht : 0<t) {e : Bag} (loc : inside (2^v*t) e)
    (fix : e.map (move (2^v*t))=e) : ∀ d∈e, d∈multiples (2^v) t := by
  let a : ℕ := 2^v
  let B := a*t
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 0<B := Nat.mul_pos ha ht
  have iterate (j : ℕ) : pushed B e j=e := by
    induction j with
    | zero => exact pushed_zero (fun d h => ⟨(loc d h).1,(loc d h).2.le⟩)
    | succ j ih => rw [← pushed_succ,ih]; exact fix
  intro d hd
  have member := hd
  rw [← iterate v] at member
  obtain ⟨j,hj,eq⟩ := Multiset.mem_map.mp member
  have md := rep_mod (B:ℤ) ((-2:ℤ)^v*j)
  rw [eq] at md
  have dvdB : (a:ℤ) ∣ (B:ℤ) := ⟨t,by simp [B]⟩
  have factor : (-2:ℤ)^v=(-1:ℤ)^v*(a:ℤ) := by dsimp [a]; rw [← mul_pow]; norm_num
  have raw : (a:ℤ) ∣ (-2:ℤ)^v*j := by rw [factor]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dv : (a:ℤ) ∣ d := Int.modEq_zero_iff_dvd.mp ((md.of_dvd dvdB).trans (Int.modEq_zero_iff_dvd.mpr raw))
  obtain ⟨i,hi⟩ := dv
  have bounds := loc d hd
  change 1 ≤ d ∧ d<(B:ℤ) at bounds
  have upp : (a:ℤ)*i<(a:ℤ)*t := by simpa only [←hi,← Nat.cast_mul] using bounds.2
  have ip : 0 < i := pos_of_mul_pos_right (by rw [←hi]; omega : 0 < (a:ℤ)*i) (by positivity)
  exact (multiples_mem ht d).mpr ⟨i,⟨by omega,lt_of_not_ge (fun h => (not_le_of_gt upp) (mul_le_mul_of_nonneg_left h (by positivity)))⟩,hi.symm⟩

end OddFixedMass
