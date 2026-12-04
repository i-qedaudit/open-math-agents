import KaprekarStabilityExceptions
import KaprekarStabilitySingletonSum
import KaprekarStabilitySmall

/-! The least half-width for every base and positive histogram size. -/
namespace KaprekarStabilityTheorem
open Polynomial KaprekarBoundaryWidth KaprekarLevelPolynomial KaprekarLevelFormula
open KaprekarStabilityEvaluation KaprekarFiberSpectrum KaprekarImageWords KaprekarFiberIntegers

def onset (b v : ℕ) : ℕ :=
  if b=2 then 0 else if b=3 then (if v≤3 then 2 else 0)
  else if v=1 then (if b=7 then 1 else 2)
  else if b=4 then (if v=2 then 2 else if v=3 then 1 else v-1)
  else if b=10 then v else v+1

theorem exact_threshold {b v t : ℕ} (hb : 2≤b) (hv : 1≤v) :
    agreesFrom b v t ↔ onset b v≤t := by
  by_cases two : b=2
  · subst b; simp only [onset,if_true,Nat.zero_le,iff_true]; exact KaprekarStabilitySmall.binary hv
  by_cases three : b=3
  · subst b; simpa [onset] using (KaprekarStabilitySmall.ternary (t:=t) hv)
  have big : 4≤b := by omega
  by_cases one : v=1
  · subst v; simpa [onset,two,three] using (KaprekarStabilitySingletonSum.threshold (t:=t) big)
  have mult : 2≤v := by omega
  by_cases four : b=4
  · subst b
    by_cases pair : v=2
    · subst v; simpa [onset] using (KaprekarStabilityExceptions.four_two (t:=t))
    by_cases triple : v=3
    · subst v; simpa [onset] using (KaprekarStabilityExceptions.four_three (t:=t))
    simpa [onset,one,pair,triple] using (KaprekarStabilityFour.large_threshold (t:=t) (by omega : 4≤v))
  by_cases ten : b=10
  · subst b; simpa [onset,one] using (KaprekarStabilityExceptions.decimal (t:=t) mult)
  simpa [onset,two,three,one,four,ten] using (KaprekarBoundaryWidth.threshold (t:=t) big mult four ten)

theorem any_polynomial {b v t : ℕ} (hb : 2≤b) (hv : 1≤v) :
    (∃ q : ℚ[X], ∀ m, t≤ m → q.eval (m:ℚ)=(formula b m v:ℚ)) ↔ onset b v≤t := by
  rw [← exact_threshold hb hv]
  constructor
  · rintro ⟨q,h⟩ m hm; exact (extrapolate hv q h m).trans (h m hm)
  · intro h
    refine ⟨(levelPoly b v).comp (X-C 2),fun m hm => ?_⟩
    simpa only [atWidth,eval_comp,eval_sub,eval_X,eval_C] using h m hm

theorem word_threshold {b v W : ℕ} (hb : 2≤b) (hv : 1≤v) (pad : Bool) :
    (∀ w, W≤w → atWidth b v (w/2)=((level b pad w v).ncard:ℚ)) ↔ 2*onset b v≤W := by
  have eq (w : ℕ) : ((level b pad w v).ncard:ℚ)=(formula b (w/2) v:ℚ) := by
    exact_mod_cast exact_level hb pad w v
  simp_rw [eq]
  constructor
  · intro h
    have e : agreesFrom b v (W/2) := by
      intro m hm
      have p := h (2*m+1) (by omega)
      simpa only [show (2*m+1)/2=m by omega] using p
    have fit := (exact_threshold hb hv).mp e
    omega
  · intro fit w hw
    have e := (exact_threshold (t:=W/2) hb hv).mpr (by omega)
    exact e (w/2) (by omega)

theorem integer_threshold {b v W : ℕ} (hb : 2≤b) (hv : 1≤v) :
    (∀ w, W≤w → atWidth b v (w/2)=({y∈integerImage b w | (integerFiber b w y).ncard=v}.ncard:ℚ)) ↔
      2*onset b v≤W := by
  simp_rw [ordinary_level hb]
  exact word_threshold hb hv false

end KaprekarStabilityTheorem
