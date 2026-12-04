import KaprekarLevelGeometry

/-! Dimensions of all dominant endpoint families, indexed by their smallest gap. -/
namespace KaprekarScaleGeometry
open Finset KaprekarImageCodes KaprekarMomentTerms KaprekarMomentWindows KaprekarMomentGeometry
open KaprekarMomentPolynomial KaprekarLevelGeometry

def exponent (b d : ℕ) := half b-d
def layerDegree (b d k : ℕ) := rank b+k*exponent b d

theorem plain_dims {b d : ℕ} (hb : 2≤b) (dh : d≤half b) (k : ℕ) :
    width b 1 d (plain k)=rank b ∧ axes b 1 d (plain k)=exponent b d := by
  rw [axes_eq hb]
  simp [plain,width,stop,start,lower,exponent,half,rank] at *; omega

theorem pure {b d : ℕ} (hb : 2≤b) (dh : d≤half b) (k : ℕ) :
    order (exponents b 1 d (plain k)) 0 0=layerDegree b d k ∧
    numerator (exponents b 1 d (plain k))=k.factorial^exponent b d := by
  obtain ⟨w,a⟩ := plain_dims hb dh k
  change (bins b 1 d (plain k)).card=exponent b d at a
  rw [order_eq,numerator_eq,w,a]
  simp [plain,layerDegree,Nat.mul_comm]

theorem mixed_lower {b d k : ℕ} (hb : 2≤b) (pd : 1≤d) (dh : d≤half b)
    {c : Term} (hc : c∈mixed k) (en : enabled b 1 d c) :
    order (exponents b 1 d c) 0 0<layerDegree b d k := by
  obtain ⟨lt,flags⟩ := mixed_bounds hc
  have upper : (bins b 1 d c).card≤exponent b d := by
    change axes b 1 d c≤_
    rw [axes_eq hb]; unfold exponent; omega
  have w : width b 1 d c≤rank b := by unfold width stop; omega
  rw [order_eq,layerDegree]
  by_cases pos : 0<exponent b d
  · nlinarith [Nat.mul_le_mul_right c.power upper,Nat.mul_lt_mul_of_pos_right lt pos]
  · have no : exponent b d=0 := by omega
    have cd := (show (bins b 1 d c).card=0 by omega)
    rw [cd,no,zero_mul,mul_zero,add_zero,add_zero]
    have eq : d=half b := by unfold exponent at no; omega
    subst d
    rcases c with ⟨t,l,h⟩
    cases l <;> cases h <;> simp [width,stop,start,lower,enabled,half,rank] at * <;> omega

end KaprekarScaleGeometry
