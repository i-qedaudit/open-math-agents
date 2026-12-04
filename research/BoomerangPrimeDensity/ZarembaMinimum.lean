import ZarembaContinuants
import ZarembaGrowth
import BoomerangRange

/-! A denominator with continued-fraction digits at most five satisfies the unrestricted minimum formula. -/
namespace ZarembaMinimum
open BoomerangWalk BoomerangMatrix BoomerangEuclid BoomerangMinimum BoomerangPrimePowers
open ZarembaContinuants

def Exact (p : ℕ) : Prop := ∀ k : ℕ, IsLeast (prices p (p ^ k)) (a (p ^ (k + 1)))

theorem short_word_bound {p q : ℕ} (prime : p.Prime) (pq : 0 < q) (qp : q < p) (k : ℕ) :
    price p (p ^ k) q ≤ p ^ (k + 1) * ((runs p q).sum + 1) := by
  have turns := BoomerangCensus.depth_le prime pq qp
  have scale : 1 ≤ p ^ k := Nat.one_le_pow _ _ prime.pos
  have enlarge := Nat.mul_le_mul_right (p ^ k) (show p - q + (runs p q).length ≤ p by omega)
  have extra := Nat.mul_le_mul_left (runs p q).length scale
  rw [Nat.mul_one] at extra
  rw [Nat.add_mul] at enlarge
  simp only [price, BoomerangEuclid.slope, Nat.add_mul, pow_succ, Nat.mul_add, Nat.mul_one]
  nlinarith only [enlarge, extra]

theorem scale_at_prime {p C : ℕ} (prime : p.Prime) (k : ℕ) (hp : 100 ≤ p)
    (cap : (7 / 4 : ℚ) ^ C ≤ (p : ℚ) ^ 2) {rs : List ℕ} (pos : Positive rs) (ne : rs ≠ [])
    (small : cost rs ≤ p ^ (k + 1) * C)
    (ret : (state (p ^ (k + 1)) rs).1 = (state (p ^ (k + 1)) rs).2) :
    state (p ^ (k + 1)) rs = ((p : ℚ), (p : ℚ)) := by
  have pn := pow_pos prime.pos (k + 1)
  have lower : p ≤ p ^ (k + 1) := by
    rw [pow_succ]
    simpa using Nat.mul_le_mul_right p (Nat.one_le_pow k p prime.pos)
  have short := (sum_lt_cost pn pos ne ret).trans_le small
  have upper := (ZarembaGrowth.scale_lt (hp.trans lower) short ret).trans_le cap
  rcases scale_cases prime (k + 1) pos ne ret with eq | high
  · exact Prod.ext eq (ret.symm.trans eq)
  · exact (not_lt_of_ge high upper).elim

theorem minimum_of_bound {p C q₀ : ℕ} (prime : p.Prime) (k : ℕ) (hp : 100 ≤ p)
    (cap : (7 / 4 : ℚ) ^ C ≤ (p : ℚ) ^ 2) (positive : 0 < q₀) (within : q₀ < p)
    (budget : price p (p ^ k) q₀ ≤ p ^ (k + 1) * C) :
    IsLeast (prices p (p ^ k)) (a (p ^ (k + 1))) := by
  let n := p ^ (k + 1)
  let t := p ^ k
  let returns : Set ℕ := {l | ∃ w : List Bool, w.length = l ∧ w.head? = some true ∧ run n w = 1}
  have upper (q : ℕ) (l : 0 < q) (u : q < p) : a n ≤ price p t q :=
    Nat.sInf_le (s := returns) (make_return prime k l u)
  have existsReturn : returns.Nonempty := ⟨_, make_return prime k positive within⟩
  obtain ⟨w, len, head, back⟩ := (Nat.sInf_mem existsReturn : a n ∈ returns)
  obtain ⟨rs, good, ne, ret, le⟩ := lower_word n head back
  have cheap : cost rs ≤ n * C := le.trans (len.le.trans ((upper q₀ positive within).trans budget))
  have scale := scale_at_prime prime k hp cap good ne cheap ret
  obtain ⟨q, lo, hi, eq⟩ := price_of_scale prime k good ne scale
  refine ⟨⟨q, lo, hi, ?_⟩, ?_⟩
  · exact (upper q lo hi).antisymm' (eq ▸ le.trans len.le)
  · rintro v ⟨j, small, big, rfl⟩
    exact upper j small big

theorem of_representation {p : ℕ} (prime : p.Prime) (rep : Represented p) : Exact p := by
  intro k
  by_cases big : 100 ≤ p
  · obtain ⟨q, pq, qp, low⟩ := short_prefix prime rep
    exact minimum_of_bound prime k big (ceiling big low) pq qp (short_word_bound prime pq qp k)
  · exact BoomerangRange.exact_minimum prime (by omega) k

theorem restricted {p : ℕ} (prime : p.Prime) (exactness : Exact p) (k : ℕ) :
    ∃ w : List Bool, Restricted (p ^ (k + 1)) w ∧ w.head? = some true ∧
      run (p ^ (k + 1)) w = 1 ∧ w.length = a (p ^ (k + 1)) := by
  obtain ⟨q, pq, qp, eq⟩ := (exactness k).1
  obtain ⟨r, us, len, head, ret⟩ := canonical_word prime k pq qp
  exact ⟨_, ⟨r, us, rfl⟩, head, ret, len.trans eq⟩

end ZarembaMinimum
