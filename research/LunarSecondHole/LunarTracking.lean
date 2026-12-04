import Mathlib

/-! A uniform estimate for the delayed scalar recurrence of normalized coefficients. -/
namespace LunarTracking
open Finset
noncomputable section

theorem walk {v : ℕ → ℝ} {A i j : ℕ} {E : ℝ} (ij : i ≤ j) (ai : A ≤ i)
    (step : ∀ k, A ≤ k → |v (k+1)-v k| ≤ E) : |v j-v i| ≤ (j-i:ℕ)*E := by
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    apply (abs_sub_le _ (v j) _).trans
    have sh : j+1-i=(j-i)+1 := by omega
    rw [sh,Nat.cast_add,Nat.cast_one]
    exact (add_le_add (step j (by omega)) ih).trans_eq (by ring)

theorem stability {v : ℕ → ℝ} {a j : ℕ} {r b B E : ℝ} (aj : a ≤ j)
    (pr : 0 ≤ r) (ur : r ≤ 1) (start : |v a-b*r^a| ≤ B)
    (step : ∀ k, a ≤ k → |v (k+1)-r*v k| ≤ E) :
    |v j-b*r^j| ≤ B+(j-a:ℕ)*E := by
  induction j,aj using Nat.le_induction with
  | base => simpa using start
  | succ j le ih =>
    have sep : v (j+1)-b*r^(j+1)=(v (j+1)-r*v j)+r*(v j-b*r^j) := by rw [pow_succ]; ring
    rw [sep]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg pr]
    have mul : r*|v j-b*r^j| ≤ |v j-b*r^j| := by nlinarith [mul_nonneg (sub_nonneg.mpr ur) (abs_nonneg (v j-b*r^j))]
    have sh : j+1-a=(j-a)+1 := by omega
    rw [sh,Nat.cast_add,Nat.cast_one]
    exact (add_le_add (step j le) (mul.trans ih)).trans_eq (by ring)

theorem power_loss {r : ℝ} (p : 0 ≤ r) (u : r ≤ 1) (j : ℕ) :
    |1-r^j| ≤ j*(1-r) := by
  have step (k : ℕ) (_ : 0 ≤ k) : |r^(k+1)-r^k| ≤ 1-r := by
    rw [pow_succ,show r^k*r-r^k = -(r^k*(1-r)) by ring,abs_neg,abs_mul,abs_of_nonneg (pow_nonneg p _),abs_of_nonneg (sub_nonneg.mpr u)]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ p u) (sub_nonneg.mpr u)).trans_eq (one_mul _)
  have t := walk (v:=fun k => r^k) (A:=0) (Nat.zero_le j) le_rfl step
  simpa [abs_sub_comm] using t

def delayed (v : ℕ → ℝ) (h k : ℕ) := if h ≤ k then v (k-h) else 0

theorem tracking {v : ℕ → ℝ} {c : ℕ → ℝ} {A d w n : ℕ} {δ V : ℝ} (pd : 0 < d)
    (pδ : 0 ≤ δ) (pV : 0 ≤ V) (bound : ∀ k, |v k| ≤ V)
    (rec : ∀ k, A ≤ k → v (k+1)-v k = -δ*∑ i∈range w,c i*delayed v (d+i) (k+1))
    (non : 0 ≤ ∑ i∈range w,c i) (cap : δ*(∑ i∈range w,c i) ≤ 1)
    (enough : A+d+w ≤ n) :
    let W := ∑ i∈range w, |c i|
    let a := A+d+w
    let R := 1-δ*(∑ i∈range w,c i)
    |v n-v A*R^n| ≤ a*δ*(V*W+|v A| *(∑ i∈range w,c i))+n*δ^2*(V*W^2*a) := by
  let W := ∑ i∈range w, |c i|
  let q := ∑ i∈range w,c i
  let a := A+d+w
  let R := 1-δ*q
  have pW : 0 ≤ W := sum_nonneg (fun _ _ => abs_nonneg _)
  have pr : 0 ≤ R := sub_nonneg.mpr cap
  have ur : R ≤ 1 := by dsimp [R,q]; nlinarith [mul_nonneg pδ non]
  have increment (k : ℕ) (hk : A ≤ k) : |v (k+1)-v k| ≤ δ*(V*W) := by
    rw [rec k hk,abs_mul,abs_neg,abs_of_nonneg pδ]
    apply mul_le_mul_of_nonneg_left _ pδ
    apply (abs_sum_le_sum_abs _ _).trans
    dsimp only [W]
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [abs_mul,mul_comm V]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold delayed
    split <;> simp_all only [abs_zero]
  have init : |v a-v A*R^a| ≤ a*δ*(V*W+|v A| *q) := by
    apply (abs_sub_le _ (v A) _).trans
    have e := walk (i:=A) (v:=v) (A:=A) (j:=a) (by dsimp [a]; omega) le_rfl increment
    have dcast : ((a-A:ℕ):ℝ) ≤ a := by exact_mod_cast Nat.sub_le a A
    have el := e.trans (mul_le_mul_of_nonneg_right dcast (by positivity))
    have fac : v A-v A*R^a = v A*(1-R^a) := by ring
    rw [fac,abs_mul]
    have er := mul_le_mul_of_nonneg_left (power_loss pr ur a) (abs_nonneg (v A))
    exact (add_le_add el er).trans_eq (by dsimp [R]; ring)
  have late (k : ℕ) (hk : a ≤ k) : |v (k+1)-R*v k| ≤ δ^2*(V*W^2*a) := by
    have idn : v (k+1)-R*v k = -δ*∑ i∈range w,c i*(delayed v (d+i) (k+1)-v k) := by
      rw [show (∑ i∈range w,c i*(delayed v (d+i) (k+1)-v k))=
          (∑ i∈range w,c i*delayed v (d+i) (k+1))-q*v k by simp only [mul_sub,sum_sub_distrib,q,sum_mul]]
      dsimp only [R]
      linear_combination rec k (by dsimp [a] at hk; omega)
    rw [idn,abs_mul,abs_neg,abs_of_nonneg pδ]
    have common : (∑ i∈range w, |c i*(delayed v (d+i) (k+1)-v k)|) ≤ W*(a*(δ*(V*W))) := by
      dsimp only [W]
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have iw := mem_range.mp hi
      rw [abs_mul,delayed,if_pos (by dsimp [a] at hk; omega),abs_sub_comm]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have e := walk (i:=k+1-(d+i)) (j:=k) (by omega) (by dsimp [a] at hk; omega) increment
      have cmp : ((k-(k+1-(d+i)):ℕ):ℝ) ≤ a := by exact_mod_cast (show k-(k+1-(d+i)) ≤ a by dsimp [a]; omega)
      exact e.trans (mul_le_mul_of_nonneg_right cmp (by positivity))
    exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans common) pδ).trans_eq (by ring)
  have est := stability enough pr ur init late
  have last : ((n-a:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n a
  exact est.trans (add_le_add_right (mul_le_mul_of_nonneg_right last (by positivity) |>.trans_eq (by ring)) _)

end
end LunarTracking
