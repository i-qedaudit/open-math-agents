import OMAReductions.R_oeis_a252486_R2

-- Credit: @i-qedaudit
-- The two seed intervals, their radii and the dyadic certificate are for sixth powers.
-- The interval method follows Dickson and the earlier A252486 reduction by @kaleidoKurt.
-- The bitset soundness argument adapts @JohannesDav's seventh-power certificate (PR 166322).

namespace A252486Finite

/-- A positive sixth-power representation with at most the indicated number of terms. -/
def Represented (slots value : ℕ) : Prop :=
  ∃ xs : List ℕ, xs.length ≤ slots ∧ (∀ b ∈ xs, 0 < b) ∧ (xs.map (· ^ 6)).sum = value

private theorem more {s t n : ℕ} (h : Represented s n) (hst : s ≤ t) : Represented t n := by
  obtain ⟨xs, hx, hp, he⟩ := h
  exact ⟨xs, hx.trans hst, hp, he⟩

private theorem add_power {s n b : ℕ} (h : Represented s n) (hb : 0 < b) :
    Represented (s+1) (b^6 + n) := by
  obtain ⟨xs, hx, hp, he⟩ := h
  exact ⟨b :: xs, by simp; omega, by simpa using And.intro hb hp, by simp [he]⟩

private def extendBits (old mask : ℕ) (bases : List ℕ) (acc : ℕ) : ℕ :=
  bases.foldl (fun z b => z ||| ((old <<< (b^6)) &&& mask)) acc

private theorem extend_sound {old mask s : ℕ} (bases : List ℕ)
    (hp : ∀ b ∈ bases, 0 < b) (ho : ∀ m, old.testBit m → Represented s m)
    (acc : ℕ) (ha : ∀ m, acc.testBit m → Represented (s+1) m) :
    ∀ m, (extendBits old mask bases acc).testBit m → Represented (s+1) m := by
  induction bases generalizing acc with
  | nil => exact ha
  | cons b bs ih =>
    apply ih (fun x hx => hp x (.tail _ hx))
    intro m hm
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with h | ⟨⟨hb, hit⟩, _⟩
    · exact ha _ h
    · simpa [Nat.add_sub_of_le hb] using add_power (ho _ hit) (hp b (.head _))

private def bits (bases : List ℕ) (mask : ℕ) : ℕ → ℕ
  | 0 => 1
  | s+1 => let old := bits bases mask s; extendBits old mask bases old

private theorem bits_sound (bases : List ℕ) (hp : ∀ b ∈ bases, 0 < b) (mask s m : ℕ)
    (hm : (bits bases mask s).testBit m) : Represented s m := by
  induction s generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨[], by simp, by simp, by simp⟩
    | succ m => simp [bits, Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
  | succ s ih =>
    exact extend_sound bases hp (fun _ h => ih _ h) _ (fun _ h => more (ih _ h) (by omega)) m hm

private def Covers (s L W : ℕ) : Prop := ∀ m, L ≤ m → m ≤ L+W → Represented s m

private theorem read_bits (bases : List ℕ) (hp : ∀ b ∈ bases, 0 < b) (s L W : ℕ)
    (table : bits bases ((1 <<< (L+W+1))-1) s >>> L = (1 <<< (W+1))-1) : Covers s L W := by
  intro m hL hU
  apply bits_sound bases hp ((1 <<< (L+W+1))-1)
  have h := congrArg (fun z : ℕ => z.testBit (m-L)) table
  change (_ >>> L).testBit (m-L) = (((1 : ℕ) <<< (W+1))-1).testBit (m-L) at h
  have mask_bit : (((1 : ℕ) <<< (W+1))-1).testBit (m-L) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hL, mask_bit] at h
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem high_seed : Covers 18 32052908 27947092 :=
  read_bits [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] (by decide)
    18 32052908 27947092 (by decide +kernel)

set_option maxRecDepth 10000 in
private theorem low_seed : Covers 52 704 (65536-704) :=
  read_bits [1,2,3,4,5,6] (by decide) 52 704 (65536-704) (by decide +kernel)

/-- The difference between consecutive sixth powers, as a polynomial in the smaller base. -/
private def gap (x : ℕ) := 6*x^5+15*x^4+20*x^3+15*x^2+6*x+1

private theorem step_eq (x : ℕ) : (x+1)^6 = x^6+gap x := by unfold gap; ring

private theorem gap_le {x y : ℕ} (h : x ≤ y) : gap x ≤ gap y := by unfold gap; gcongr

private theorem extend {s L W : ℕ} (cover : Covers s L W) (r : ℕ)
    (overlap : ∀ j < r, gap j ≤ W+1) : Covers (s+1) L (W+r^6) := by
  induction r with
  | zero =>
    intro m hL hU
    exact more (cover _ hL (by simpa using hU)) (by omega)
  | succ r ih =>
    intro m hL hU
    by_cases hm : m ≤ L+(W+r^6)
    · exact ih (fun j hj => overlap j (by omega)) _ hL hm
    · have hg := overlap r (by omega)
      have he := step_eq r
      have hLo : L ≤ m-(r+1)^6 := by omega
      have hHi : m-(r+1)^6 ≤ L+W := by omega
      have hx : (r+1)^6+(m-(r+1)^6) = m := by omega
      simpa only [hx] using add_power (cover _ hLo hHi) (Nat.zero_lt_succ r)

private theorem extend_radius {s L W : ℕ} (h : Covers s L W) (r : ℕ)
    (hr : gap (r-1) ≤ W+1) : Covers (s+1) L (W+r^6) :=
  extend h r (fun _ hj => (gap_le (by omega)).trans hr)

private theorem shrink {s L W W' : ℕ} (h : Covers s L W) (hw : W' ≤ W) : Covers s L W' :=
  fun m hL hU => h m hL (by omega)

private theorem extend_dyadic {s L e : ℕ} (h : Covers s L (2^e)) (he : 3 ≤ e) :
    Covers (s+1) L (2^(6*((e-3)/5))) := by
  let k := (e-3)/5
  have upper : 5*k+3 ≤ e := by dsimp [k]; omega
  have h' := extend h (2^k) (by
    intro j hj
    have hgap : gap j ≤ 6*(j+1)^5 := by unfold gap; ring_nf; omega
    have hp : (j+1)^5 ≤ (2^k)^5 := Nat.pow_le_pow_left (by omega) 5
    have hp' : 8*(2^k)^5 = 2^(5*k+3) := by rw [pow_add, ← pow_mul]; ring_nf
    calc
      gap j ≤ 6*(j+1)^5 := hgap
      _ ≤ 8*(2^k)^5 := by omega
      _ = 2^(5*k+3) := hp'
      _ ≤ 2^e+1 := by have := Nat.pow_le_pow_right (by decide : 0 < 2) upper; omega)
  apply shrink h'
  change 2^(6*k) ≤ 2^e+(2^k)^6
  calc
    2^(6*k) = (2^k)^6 := by rw [← pow_mul, Nat.mul_comm k 6]
    _ ≤ 2^e+(2^k)^6 := Nat.le_add_left _ _

private def exponent (e : ℕ) : ℕ → ℕ
  | 0 => e
  | n+1 => 6*((exponent e n-3)/5)

private theorem exponent_large {e : ℕ} (he : 30 ≤ e) (n : ℕ) : 30 ≤ exponent e n := by
  induction n with
  | zero => exact he
  | succ n ih => simp only [exponent]; omega

private theorem iterate_dyadic {s L e : ℕ} (h : Covers s L (2^e)) (he : 30 ≤ e) (n : ℕ) :
    Covers (s+n) L (2^(exponent e n)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact extend_dyadic ih (by have := exponent_large he n; omega)

private def grown (W : ℕ) : List ℕ → ℕ
  | [] => W
  | r :: rs => grown (W+r^6) rs

private def fits (W : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => decide (gap (r-1) ≤ W+1) && fits (W+r^6) rs

private theorem grow {s L W : ℕ} (h : Covers s L W) (rs : List ℕ) (ok : fits W rs) :
    Covers (s+rs.length) L (grown W rs) := by
  induction rs generalizing s W with
  | nil => exact h
  | cons r rs ih =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hr, hs⟩ := ok
    have h' := ih (extend_radius h r hr) hs
    change Covers (s+(rs.length+1)) L (grown (W+r^6) rs)
    rwa [show s+(rs.length+1) = s+1+rs.length by omega]

private def lowRadii := [6,7,8,10,12,15,19]
private def highRadii := [22,30,43,65,107,192,386,890,2422,8046,33973,191314,1522189]

/-- Every integer from 704 through the stated bound has a representation using at most 63 terms. -/
theorem finite_cover (m : ℕ) (hm : 704 ≤ m) (hu : m ≤ 2^33462) : Represented 63 m := by
  by_cases hsmall : m ≤ 32052908
  · have h : Covers 59 704 62913771 := grow low_seed lowRadii (by decide)
    exact more (h m hm (by omega)) (by decide)
  · have h := grow high_seed highRadii (by decide)
    have h31 : Covers 31 32052908 (2^123) := shrink h (by decide)
    have h63 : Covers 63 32052908 (2^33462) := iterate_dyadic h31 (by decide) 32
    exact h63 m (by omega) (hu.trans (Nat.le_add_left _ _))

end A252486Finite

theorem OMA.solution : OMA.R_oeis_a252486_R2.H1 := by
  intro N hL hU
  exact A252486Finite.finite_cover N hL (hU.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 10000 ≤ 33462)))
