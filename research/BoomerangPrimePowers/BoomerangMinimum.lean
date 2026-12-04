import BoomerangGrowth
import BoomerangNormal
import BoomerangEuclid

/-! Identification of the original minimum with the finite Euclidean price list. -/
namespace BoomerangMinimum
open BoomerangWalk BoomerangGrowth BoomerangMatrix BoomerangIntegers BoomerangNormal BoomerangEuclid

theorem sum_lt_cost {n : ℕ} (pn : 0 < n) {rs : List ℕ} (pos : Positive rs) (ne : rs ≠ [])
    (eq : (state n rs).1 = (state n rs).2) : rs.sum < cost rs := by
  cases rs with
  | nil => contradiction
  | cons r rs =>
    cases rs with
    | nil =>
      have pr := pos r (by simp)
      have t : (0 : ℚ) < r / (n : ℚ) := by positivity
      change (r : ℚ) / n * 1 + 1 = 1 at eq
      linarith
    | cons a as => simp [cost]

theorem scale_one {p C : ℕ} (prime : p.Prime) (k : ℕ) (ceiling : 2 ^ C ≤ p ^ 2)
    {rs : List ℕ} (pos : Positive rs) (ne : rs ≠ []) (small : cost rs ≤ p ^ (k + 1) * C)
    (ret : (state (p ^ (k + 1)) rs).1 = (state (p ^ (k + 1)) rs).2) :
    state (p ^ (k + 1)) rs = ((p : ℚ), (p : ℚ)) := by
  have pn := pow_pos prime.pos (k + 1)
  have strict := (sum_lt_cost pn pos ne ret).trans_le small
  have low := scale_lt pn strict ret
  rcases scale_cases prime (k + 1) pos ne ret with eq|high
  · exact Prod.ext eq (ret.symm.trans eq)
  · have upper : (2 : ℚ) ^ C ≤ p ^ 2 := by exact_mod_cast ceiling
    exact (not_lt_of_ge high (low.trans_le upper)).elim

theorem price_of_scale {p : ℕ} (prime : p.Prime) (k : ℕ) {rs : List ℕ} (pos : Positive rs) (ne : rs ≠ [])
    (ret : state (p ^ (k + 1)) rs = ((p : ℚ), (p : ℚ))) :
    ∃ q : ℕ, 0 < q ∧ q < p ∧ cost rs = price p (p ^ k) q := by
  cases rs with
  | nil => contradiction
  | cons r rs =>
    let t := p ^ k
    let n := p ^ (k + 1)
    have pt : 0 < t := pow_pos prime.pos _
    have pn : 0 < n := pow_pos prime.pos _
    have form : n = p * t := by dsimp [n, t]; rw [pow_succ, Nat.mul_comm]
    obtain ⟨us, good, eq⟩ := integral_prefix prime (k + 1) r rs pos ret
    have b := congrArg Prod.snd ret
    have a := congrArg Prod.fst ret
    change (state n rs).1 = p at b
    change (r : ℚ) / n * (state n rs).1 + (state n rs).2 = p at a
    change rs = lengths n us at eq
    rw [eq, whole_state pn us] at b a
    change ((whole us).1 : ℚ) = p at b
    have x : (whole us).1 = p := by exact_mod_cast b
    let q := (whole us).2
    have pq : 0 < q := (whole_bounds good).1
    change (r : ℚ) / n * ((whole us).1 : ℚ) + q = p at a
    rw [x, form, Nat.cast_mul] at a
    have pp : (p : ℚ) ≠ 0 := by exact_mod_cast prime.ne_zero
    have tt : (t : ℚ) ≠ 0 := by positivity
    field_simp at a
    have balance : r + q * t = p * t := by
      exact_mod_cast (by linear_combination a :
        (r : ℚ) + q * t = (p : ℚ) * t)
    have pr := pos r (by simp)
    have qp : q < p := by
      by_contra! le
      have h := Nat.mul_le_mul_right t le
      omega
    have last : r = (p - q) * t := by rw [Nat.sub_mul]; omega
    have len := (whole_bounds good).2.2
    have back := decode_whole good (fuel := p) (by omega)
    change decode p (whole us).1 q = us at back
    rw [x] at back
    refine ⟨q, pq, qp, ?_⟩
    change cost (r :: rs) = price p t q
    rw [eq, last, form, final_cost, price, BoomerangEuclid.slope]
    change _ = (_ * (decode p p q).sum + _) * _ + (decode p p q).length
    rw [back]

def prices (p t : ℕ) : Set ℕ := {v | ∃ q, 0 < q ∧ q < p ∧ price p t q = v}

theorem minimum {p C : ℕ} (prime : p.Prime) (k : ℕ) (ceiling : 2 ^ C ≤ p ^ 2) {q₀ : ℕ}
    (positive : 0 < q₀) (within : q₀ < p) (budget : price p (p ^ k) q₀ ≤ p ^ (k + 1) * C) :
    IsLeast (prices p (p ^ k)) (a (p ^ (k + 1))) := by
  let n := p ^ (k + 1)
  let t := p ^ k
  let S : Set ℕ := {l | ∃ w : List Bool, w.length = l ∧ w.head? = some true ∧ run n w = 1}
  have upper (q : ℕ) (l : 0 < q) (u : q < p) : a n ≤ price p t q :=
    Nat.sInf_le (s := S) (make_return prime k l u)
  have existsS : S.Nonempty := ⟨price p t q₀, make_return prime k positive within⟩
  obtain ⟨w, len, head, back⟩ := (Nat.sInf_mem existsS : a n ∈ S)
  obtain ⟨rs, good, ne, ret, le⟩ := lower_word n head back
  have budget' : cost rs ≤ n * C := le.trans (len.le.trans ((upper q₀ positive within).trans budget))
  have scale := scale_one prime k ceiling good ne budget' ret
  obtain ⟨q, l, u, eq⟩ := price_of_scale prime k good ne scale
  refine ⟨⟨q, l, u, ?_⟩, ?_⟩
  · exact (upper q l u).antisymm' (eq ▸ le.trans len.le)
  · rintro v ⟨j, jp, jl, rfl⟩
    exact upper j jp jl

/-- One affordable word at exponent one proves the exact minimum for every exponent. -/
theorem across_exponents {p C q₀ : ℕ} (prime : p.Prime) (ceiling : 2 ^ C ≤ p ^ 2)
    (positive : 0 < q₀) (within : q₀ < p) (budget : price p 1 q₀ ≤ p * C) (k : ℕ) :
    IsLeast (prices p (p ^ k)) (a (p ^ (k + 1))) := by
  apply minimum prime k ceiling positive within
  let t := p ^ k
  have pt : 1 ≤ t := Nat.one_le_pow _ _ prime.pos
  have l := Nat.mul_le_mul_right t budget
  have d : (runs p q₀).length ≤ (runs p q₀).length * t := by
    simpa using Nat.mul_le_mul_left (runs p q₀).length pt
  change BoomerangEuclid.slope p q₀ * t + (runs p q₀).length ≤ p ^ (k + 1) * C
  change (BoomerangEuclid.slope p q₀ * 1 + (runs p q₀).length) * t ≤ p * C * t at l
  rw [pow_succ]
  change _ ≤ t * p * C
  nlinarith only [l, d]

end BoomerangMinimum
