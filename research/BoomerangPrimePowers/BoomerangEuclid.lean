import BoomerangIntegers

/-! The possible integer prefixes before the final reciprocal are indexed by q = 1,...,p-1. -/
namespace BoomerangEuclid
open BoomerangWalk BoomerangIntegers

def runs (p q : ℕ) := decode p p q
def slope (p q : ℕ) := p * (runs p q).sum + (p - q)
/-- Cost of the return through the integer pair (p,q) with scale parameter t. -/
def price (p t q : ℕ) := slope p q * t + (runs p q).length

theorem decode_for {fuel x y : ℕ} (hx : x ≤ fuel) (py : 0 < y) (yx : y ≤ x) (co : x.Coprime y) :
    Positive (decode fuel x y) ∧ whole (decode fuel x y) = (x, y) := by
  induction fuel generalizing x y with
  | zero => omega
  | succ fuel ih =>
    by_cases lt : y < x
    · let u := (x - 1) / y
      let z := x - u * y
      have pu : 0 < u := (Nat.div_pos (by omega : y ≤ x - 1) py)
      have l : u * y ≤ x - 1 := Nat.div_mul_le_self _ _
      have modL := Nat.mod_lt (x - 1) py
      have rem := Nat.div_add_mod (x - 1) y
      rw [Nat.mul_comm y] at rem
      change u * y + (x - 1)%y = x - 1 at rem
      have pz : 0 < z := by dsimp [z]; omega
      have zy : z ≤ y := by dsimp [z]; omega
      have cz : y.Coprime z := by
        change y.gcd (x - u * y) = 1
        rw [Nat.gcd_sub_mul_right_right (by omega : u * y ≤ x), Nat.gcd_comm]
        exact co
      obtain ⟨hp, eq⟩ := ih (by omega : y ≤ fuel) pz zy cz
      rw [decode, if_pos lt]
      change Positive (u :: decode fuel y z) ∧ whole (u :: decode fuel y z) = (x, y)
      refine ⟨fun i hi => (List.mem_cons.mp hi).elim (fun a => a ▸ pu) (hp i), ?_⟩
      rw [whole, eq]
      exact Prod.ext (by dsimp [z]; omega) rfl
    · have same : y = x := by omega
      subst y
      have one : x = 1 := by simpa using co.gcd_eq_one
      subst x
      simp [decode, Positive, whole]

theorem at_prime {p q : ℕ} (prime : p.Prime) (pq : 0 < q) (qp : q < p) :
    Positive (runs p q) ∧ whole (runs p q) = (p, q) := by
  apply decode_for le_rfl pq qp.le
  exact prime.coprime_iff_not_dvd.mpr (fun d => qp.not_ge (Nat.le_of_dvd pq d))

theorem final_cost (p t q : ℕ) (us : List ℕ) :
    cost (((p - q) * t) :: lengths (p * t) us) = (p * us.sum + (p - q)) * t + us.length := by
  simp only [cost, List.sum_cons, List.length_cons, Nat.add_sub_cancel, lengths_sum]
  simp [lengths]
  ring

/-- The last run completes the integer prefix with endpoint (p,q). -/
def returnWord (p k q : ℕ) : List Bool :=
  word (((p - q) * p ^ k) :: lengths (p ^ (k + 1)) (runs p q))

theorem returnWord_spec {p q : ℕ} (prime : p.Prime) (k : ℕ) (pq : 0 < q) (qp : q < p) :
    (returnWord p k q).length = price p (p ^ k) q ∧ (returnWord p k q).head? = some true ∧
      run (p ^ (k + 1)) (returnWord p k q) = 1 := by
  let t := p ^ k
  let n := p ^ (k + 1)
  let us := runs p q
  have pt : 0 < t := pow_pos prime.pos _
  have pn : 0 < n := pow_pos prime.pos _
  have form : n = p * t := by dsimp [n, t]; rw [pow_succ, Nat.mul_comm]
  obtain ⟨good, v⟩ := at_prime prime pq qp
  have lift := whole_state pn us
  change whole us = (p, q) at v
  rw [v] at lift
  let r := (p - q) * t
  have pr : 0 < r := Nat.mul_pos (Nat.sub_pos_of_lt qp) pt
  have pos : Positive (r :: lengths n us) := by
    intro a ha
    exact (List.mem_cons.mp ha).elim (fun eq => eq ▸ pr) (lengths_pos pn good a)
  have ret : (state n (r :: lengths n us)).1 = (state n (r :: lengths n us)).2 := by
    change (r : ℚ) / n * (state n (lengths n us)).1 + (state n (lengths n us)).2 = (state n (lengths n us)).1
    rw [lift, form]
    simp only [r, Nat.cast_mul, Nat.cast_sub qp.le]
    have pp : (p : ℚ) ≠ 0 := by exact_mod_cast prime.ne_zero
    have tt : (t : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨(word_length _).trans (by change cost (r :: lengths n us) = _; rw [form, final_cost]; rfl),
    word_head pos (by simp), ?_⟩
  change run n (word (r :: lengths n us)) = 1
  rw [word_value, value, readout, ret, div_self]
  linarith [(state_ge_one n (r :: lengths n us)).2]

theorem canonical_word {p q : ℕ} (prime : p.Prime) (k : ℕ) (pq : 0 < q) (qp : q < p) :
    ∃ r us, let w := word (r :: lengths (p ^ (k + 1)) us)
            w.length = price p (p ^ k) q ∧ w.head? = some true ∧ run (p ^ (k + 1)) w = 1 := by
  exact ⟨(p - q) * p ^ k, runs p q, returnWord_spec prime k pq qp⟩

theorem word_reciprocals (rs : List ℕ) : (word rs).count false = rs.length - 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => simp [word, List.count_replicate]
    | cons s xs =>
      rw [word, if_neg (List.cons_ne_nil _ _), List.count_append, List.count_append, ih]
      simp [List.count_replicate]

theorem returnWord_reciprocals (p k q : ℕ) : (returnWord p k q).count false = (runs p q).length := by
  simp [returnWord, word_reciprocals, lengths]

theorem make_return {p q : ℕ} (prime : p.Prime) (k : ℕ) (pq : 0 < q) (qp : q < p) :
    ∃ w, w.length = price p (p ^ k) q ∧ w.head? = some true ∧ run (p ^ (k + 1)) w = 1 := by
  obtain ⟨r, us, h⟩ := canonical_word prime k pq qp
  exact ⟨word (r :: lengths (p ^ (k + 1)) us), h⟩

end BoomerangEuclid
