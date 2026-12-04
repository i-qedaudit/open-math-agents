import EndpointParameters
import EndpointBessel
import EndpointMoments

/-! Conversion of the energy correction into the endpoint value and one-sided derivative. -/
namespace EndpointExpansion
open EndpointParameters EndpointProfile EndpointBessel Real
noncomputable section

def energyCoefficient := (constant^2+14*constant-3)/72
def limitValue := 2/(2+constant)
def meshCoefficient := (3*limitValue^2+limitValue-1)/36
def linearCoefficient := 8*meshCoefficient

theorem value_bessel : limitValue = 2/(2+kAtTwo 0/kAtTwo 1) := by rw [limitValue,ratio]
theorem linear_in_value : linearCoefficient = 2*(3*limitValue^2+limitValue-1)/9 := by
  unfold linearCoefficient meshCoefficient
  ring

theorem identities :
    (2+constant)*limitValue = 2 ∧
    (2+constant)*meshCoefficient+(5/24+energyCoefficient)*limitValue=1/3 := by
  have pos : 0 < 2+constant := by linarith [constant_bounds.1]
  unfold meshCoefficient limitValue energyCoefficient
  constructor <;> field_simp
  ring

private theorem bands :
    |limitValue| ≤ 1 ∧ |meshCoefficient| ≤ 1 ∧ |5/24+energyCoefficient| ≤ 1 := by
  have cp := constant_bounds.1
  have hi := constant_bounds.2
  have pos : 0 < 2+constant := by linarith
  have lp : 0 ≤ limitValue := (div_pos (by norm_num) pos).le
  have l1 : limitValue ≤ 1 := (div_le_one pos).mpr (by linarith)
  have l2 := pow_le_one₀ lp l1 (n:=2)
  have c2 := pow_le_one₀ cp.le hi (n:=2)
  rw [abs_of_nonneg lp,meshCoefficient,energyCoefficient,abs_le,abs_le]
  exact ⟨l1,⟨by nlinarith [sq_nonneg limitValue],by nlinarith⟩,by constructor <;> nlinarith [sq_nonneg constant]⟩

theorem endpoint_bound {h E K : ℝ} (hh : 0 < h) (cap : h ≤ 1) (nonneg : 0 ≤ E) (cost : 0 ≤ K)
    (estimate : |E-(constant+energyCoefficient*h^2)| ≤ K*h^4) :
    |green h E-limitValue-linearCoefficient*chord h| ≤ 256*(2*K+12)*(chord h)^2 := by
  let A := 2+constant
  let B := 5/24+energyCoefficient
  let den := outer h+E
  let predicted := limitValue+meshCoefficient*h^2
  have h2 : h^2 ≤ 1 := pow_le_one₀ hh.le cap
  obtain ⟨hn,hb,hpos⟩ := uniform_bounds hh cap
  have dp : 1 ≤ den := by dsimp [den]; linarith
  have dpos : 0 < den := by linarith
  have rem : |den-(A+B*h^2)| ≤ (1+K)*h^4 := by
    calc |den-(A+B*h^2)| =
        |(outer h-(2+5*h^2/24))+(E-(constant+energyCoefficient*h^2))| := by dsimp [den,A,B]; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hb estimate).trans_eq (by ring))
  have small : |predicted| ≤ 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg h)]
    nlinarith [bands.1,mul_le_mul_of_nonneg_right bands.2.1 (sq_nonneg h)]
  have product : |B*meshCoefficient| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul bands.2.2 bands.2.1 (abs_nonneg _) zero_le_one
  have alg : numerator h-den*predicted =
      (numerator h-(2+h^2/3))-(den-(A+B*h^2))*predicted-B*meshCoefficient*h^4 := by
    have l : A*limitValue=2 := identities.1
    have g : A*meshCoefficient+B*limitValue=1/3 := identities.2
    dsimp [predicted]
    linear_combination -l-h^2*g
  have residual : |numerator h-den*predicted| ≤ (2*K+4)*h^4 := by
    rw [alg]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_sub _ _) le_rfl).trans
    simp only [abs_mul,abs_of_nonneg (pow_nonneg hh.le 4)] at *
    nlinarith [mul_le_mul rem small (abs_nonneg _) (mul_nonneg (by linarith) (pow_nonneg hh.le 4)),
      mul_le_mul_of_nonneg_right product (pow_nonneg hh.le 4)]
  have grid : |green h E-predicted| ≤ (2*K+4)*h^4 := by
    have eq : green h E-predicted=(numerator h-den*predicted)/den := by change numerator h/den-_=_; field_simp
    rw [eq,abs_div,abs_of_pos dpos,div_le_iff₀ dpos]
    exact residual.trans (by nlinarith [mul_nonneg (show 0 ≤ (2*K+4)*h^4 by positivity) (sub_nonneg.mpr dp)])
  obtain ⟨wp,lower,err⟩ := chord_bounds hh cap
  have conversion : |meshCoefficient*(h^2-8*chord h)| ≤ 8*h^4 := by
    have eq : h^2-8*chord h = -(8*(chord h-h^2/8)) := by ring
    rw [eq,abs_mul,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
    exact (mul_le_mul bands.2.1 (mul_le_mul_of_nonneg_left err (by norm_num))
      (mul_nonneg (by norm_num) (abs_nonneg _)) zero_le_one).trans_eq (one_mul _)
  have square := pow_le_pow_left₀ (sq_nonneg h) lower 2
  have eq : green h E-limitValue-linearCoefficient*chord h =
      (green h E-predicted)+meshCoefficient*(h^2-8*chord h) := by unfold linearCoefficient; dsimp [predicted]; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  apply (add_le_add grid conversion).trans
  nlinarith [mul_le_mul_of_nonneg_left square (show 0 ≤ 2*K+12 by linarith)]

end
end EndpointExpansion
