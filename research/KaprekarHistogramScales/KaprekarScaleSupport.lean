import KaprekarScaleMoments

/-! A common compact interval for the conditional distributions of rescaled class sizes. -/
namespace KaprekarScaleSupport
open Finset KaprekarImageCodes KaprekarFiberHistogram KaprekarSlotCounts KaprekarScaleFamilies
open KaprekarFiberEndpoints KaprekarFiberSizes KaprekarFiberFactors KaprekarScaleMoments

theorem family_bound {b w d : ℕ} (hb : 2 ≤ b) (pad : Bool) {y : KaprekarHistograms.Hist b}
    (hy : y∈histograms b pad w d) :
    (fiber b pad w y).ncard ≤ (w/2) ^ KaprekarScaleGeometry.exponent b d + 2 := by
  obtain ⟨hw,pd,dh,p,hp,rfl⟩ := mem_layer.mp hy
  have adm := valid hw pd dh hp
  obtain ⟨rng,cap⟩ := (mem_choices ..).mp hp
  rw [count_fiber hb pad adm,many_weight le_rfl (pd.trans dh) pd dh adm.2.2.2.2.1]
  have indices : (Icc (max (1-1) d) (interior b)).card = KaprekarScaleGeometry.exponent b d := by
    rw [Nat.card_Icc]
    unfold KaprekarFiberFactors.interior KaprekarScaleGeometry.exponent half
    unfold half at dh
    omega
  have plain : product p (max (1-1) d) (interior b) ≤ (w/2) ^ KaprekarScaleGeometry.exponent b d := by
    unfold product
    rw [← indices,← prod_const]
    apply prod_le_prod'
    intro j _
    have h := Multiset.count_le_card j p
    omega
  have lo : lowExtra b 1 d p ≤ 1 := by unfold lowExtra; split <;> decide
  have hi : highExtra b 1 d p ≤ 1 := by unfold highExtra; split <;> decide
  omega

theorem support {b w d : ℕ} (hb : 2 ≤ b) (pad : Bool) {y : KaprekarHistograms.Hist b}
    (hy : y∈histograms b pad w d) :
    ((fiber b pad w y).ncard:ℚ) / ((w/2:ℕ):ℚ) ^ KaprekarScaleGeometry.exponent b d ∈ Set.Icc 0 3 := by
  have hw := (mem_layer.mp hy).1
  have mpos : (0:ℚ) < (w/2:ℕ) := by exact_mod_cast (show 0 < w/2 by omega)
  have mone : (1:ℚ) ≤ (w/2:ℕ) := by exact_mod_cast (show 1 ≤ w/2 by omega)
  have power := one_le_pow₀ mone (n:=KaprekarScaleGeometry.exponent b d)
  have bound : ((fiber b pad w y).ncard:ℚ) ≤ ((w/2:ℕ):ℚ)^KaprekarScaleGeometry.exponent b d+2 := by
    exact_mod_cast family_bound hb pad hy
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

end KaprekarScaleSupport
