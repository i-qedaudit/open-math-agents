import Trace

/-! Palindromic arrangements of equal-length octal blocks sharing their first successor. -/

namespace OctalDelay
open OMA.S_oeis_a306599

private def framed {α : Type} (word : α → List ℕ) (g : ℕ) (c : α) : List α → List ℕ
  | [] => word c
  | b::bs => word b ++ List.replicate g 0 ++ framed word g c bs ++ List.replicate g 0 ++ word b

private def packed {α : Type} (B : ℕ) (v : α → ℕ) (c : α) : List α → ℕ
  | [] => v c
  | b::bs => v b + B * packed B v c bs + B^(2*bs.length+2) * v b

private theorem framed_length {α : Type} (word : α → List ℕ) (g l : ℕ) (c : α) (xs : List α)
    (h : ∀ b, (word b).length = l) :
    (framed word g c xs).length = 2*xs.length*(l+g)+l := by
  induction xs with
  | nil => simp [framed, h]
  | cons b bs ih =>
    simp only [framed, List.length_append, List.length_replicate, List.length_cons, ih, h]
    ring

private theorem framed_reverse {α : Type} (word : α → List ℕ) (g : ℕ) (c : α) (xs : List α) :
    (framed word g c xs).reverse = framed (fun b => (word b).reverse) g c xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [framed, ih, List.append_assoc]

private theorem framed_value {α : Type} (word : α → List ℕ) (g l : ℕ) (c : α) (xs : List α)
    (h : ∀ b, (word b).length = l) :
    Nat.ofDigits 8 (framed word g c xs) = packed (8^(l+g)) (fun b => Nat.ofDigits 8 (word b)) c xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [framed, packed, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, mul_zero,
      add_zero, List.length_append, List.length_replicate, framed_length word g l c bs h, h, ih]
    rw [show l+g+(2*bs.length*(l+g)+l)+g = (l+g)*(2*bs.length+2) by ring, pow_mul]

private theorem framed_canonical {α : Type} (v : α → ℕ) (hv : ∀ b, 0 < v b)
    (g : ℕ) (c : α) (xs : List α) :
    let f := framed (fun b => Nat.digits 8 (v b)) g c xs
    Nat.digits 8 (Nat.ofDigits 8 f) = f := by
  dsimp only
  apply Nat.digits_ofDigits _ (by decide)
  · intro d hd
    induction xs with
    | nil => exact Nat.digits_lt_base (by decide : 1 < 8) hd
    | cons b bs ih =>
      simp only [framed, List.mem_append, List.mem_replicate] at hd
      rcases hd with (((ha | ha) | ha) | ha) | ha
      · exact Nat.digits_lt_base (by decide : 1 < 8) ha
      · omega
      · exact ih ha
      · omega
      · exact Nat.digits_lt_base (by decide : 1 < 8) ha
  · intro hne
    cases xs with
    | nil => exact Nat.getLast_digit_ne_zero 8 (hv c).ne'
    | cons b bs =>
      have hh : Nat.digits 8 (v b) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (hv b).ne'
      simp only [framed, List.getLast_append_of_right_ne_nil _ _ hh]
      exact Nat.getLast_digit_ne_zero 8 (hv b).ne'

private theorem packed_add {α : Type} (B : ℕ) (v f : α → ℕ) (c : α) (xs : List α) :
    packed B v c xs + packed B f c xs = packed B (fun b => v b + f b) c xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [packed]
    rw [←ih]
    ring

private theorem factor_snoc (B k : ℕ) : factor B (k+1) = factor B k + B^(k+1) := by
  induction k with
  | zero => simp [factor, add_comm]
  | succ k ih =>
    change 1 + B*factor B (k+1) = (1 + B*factor B k) + B^(k+1+1)
    rw [ih, pow_succ]
    ring

private theorem packed_const {α : Type} (B z : ℕ) (c : α) (xs : List α) :
    packed B (fun _ => z) c xs = factor B (2*xs.length) * z := by
  induction xs with
  | nil => simp [packed, factor]
  | cons b bs ih =>
    simp only [packed, List.length_cons, ih]
    rw [show 2*(bs.length+1) = (2*bs.length+1)+1 by omega, factor_snoc]
    simp only [factor]
    ring

theorem common_step_frame {α : Type} (v : α → ℕ) (z l w : ℕ) (hv : ∀ b, 0 < v b)
    (heq : ∀ b, (Nat.digits 8 (v b)).length = l) (hw : l ≤ w) (hs : ∀ b, step (v b) = z)
    (c : α) (xs : List α) :
    step (packed (8^w) v c xs) = factor (8^w) (2*xs.length) * z := by
  let word b := Nat.digits 8 (v b)
  let g := w-l
  have hg : l+g = w := Nat.add_sub_of_le hw
  have hf := framed_value word g l c xs heq
  simp only [word, Nat.ofDigits_digits, hg] at hf
  unfold step
  rw [←hf, framed_canonical v hv, framed_reverse, hf]
  rw [framed_value (fun b => (word b).reverse) g l c xs
    (by intro b; simpa [word] using heq b), hg, packed_add]
  have hfun : (fun b => v b + Nat.ofDigits 8 (word b).reverse) = fun _ => z := funext hs
  rw [hfun, packed_const]

private theorem framed_nonpal {α : Type} (v : α → ℕ) (l w : ℕ) (hv : ∀ b, 0 < v b)
    (heq : ∀ b, (Nat.digits 8 (v b)).length = l) (hw : l ≤ w) (c b : α) (xs : List α)
    (hn : ¬ IsOctalPalindrome (v b)) :
    ¬ IsOctalPalindrome (packed (8^w) v c (b :: xs)) := by
  let word a := Nat.digits 8 (v a)
  let g := w-l
  have hf := framed_value word g l c (b::xs) heq
  simp only [word, Nat.ofDigits_digits, show l+g=w from Nat.add_sub_of_le hw] at hf
  unfold IsOctalPalindrome
  rw [←hf, framed_canonical v hv, framed_reverse]
  intro hh
  have ht := congrArg (List.take l) hh
  simp only [framed, List.append_assoc] at ht
  rw [←heq b] at ht
  have hr : ((Nat.digits 8 (v b)).reverse).length = (Nat.digits 8 (v b)).length :=
    List.length_reverse
  have left {α} (d u : List α) (L : ℕ) (h : d.length=L) : (d++u).take L = d := by
    subst L
    simp
  rw [left _ _ _ hr, left _ _ _ rfl] at ht
  exact hn ht


private theorem packed_cast {α : Type} (B d : ℕ) (hB : (B : ZMod d) = 1)
    (v : α → ℕ) (c : α) (xs : List α) :
    (packed B v c xs : ZMod d) = v c + 2 * (xs.map (fun b => (v b : ZMod d))).sum := by
  induction xs with
  | nil => simp [packed]
  | cons b bs ih =>
    simp only [packed, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hB, one_pow, one_mul, ih,
      List.map_cons, List.sum_cons]
    ring

/-- Two equal-length seeds with a common successor generate all residue classes modulo odd d
when their greatest common divisor is a power of two. -/
theorem all_residues_of_pair (x y t k d a H : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hl : (Nat.digits 8 x).length = (Nat.digits 8 y).length) (hs : step x = step y)
    (hk : x.gcd y = 2^k) (ht : FirstHit x (t+1)) (hd : Odd d) :
    ∃ N : ℕ, H < N ∧ N ≡ a [MOD d] ∧ FirstHit N (t+1) := by
  have hdpos : 0 < d := by obtain ⟨q,hq⟩ := hd; omega
  let _ : NeZero d := ⟨hdpos.ne'⟩
  obtain ⟨q,hq⟩ := hd
  let inv : ZMod d := q+1
  have hi : (2 : ZMod d)*inv=1 := by
    have hn : 2*(q+1) = d+1 := by omega
    have hc := congrArg (fun n : ℕ => (n : ZMod d)) hn
    simpa [inv] using hc
  have hz := Nat.gcd_eq_gcd_ab x y
  rw [hk] at hz
  have hbez : (2 : ZMod d)^k = (x : ZMod d)*(x.gcdA y : ZMod d) +
      (y : ZMod d)*(x.gcdB y : ZMod d) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod d)) hz
  let E : ZMod d := inv^(k+1)*((a : ZMod d)-3*x)
  let A := ((x.gcdA y : ZMod d)*E).val
  let C := ((x.gcdB y : ZMod d)*E).val
  let v : Bool → ℕ := fun b => if b then y else x
  let xs := List.replicate A false ++ List.replicate C true
  let L := (Nat.digits 8 (step^[t+1] x)).length
  let w := d.totient * L
  let B := 8^w
  have hL : L ≤ w := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hdpos)
  have hf : (Nat.digits 8 x).length ≤ w := le_trans
    (Nat.le_length_digits_le 8 _ _ (iterate_mono x (Nat.zero_le (t+1)))) hL
  have hv : ∀ b, 0 < v b := by intro b; cases b <;> assumption
  have hlen : ∀ b, (Nat.digits 8 (v b)).length = (Nat.digits 8 x).length := by
    intro b; cases b <;> simp [v, hl]
  have heq : ∀ b, step (v b) = step x := by intro b; cases b <;> simp [v, hs]
  have hcop : Nat.Coprime 8 d := (Nat.coprime_two_left.mpr ⟨q,hq⟩).pow_left 3
  have hbmod : B ≡ 1 [MOD d] := by
    simpa [B, w, pow_mul] using Nat.ModEq.pow L (Nat.ModEq.pow_totient hcop)
  have hB : (B : ZMod d) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff B 1 d).mpr hbmod
  let N := packed B v false (false::xs)
  have hN : N ≡ a [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [show N = packed B v false (false::xs) from rfl, packed_cast B d hB]
    simp only [xs, List.map_cons, List.map_append, List.map_replicate, List.sum_cons,
      List.sum_append, List.sum_replicate, nsmul_eq_mul, v, Bool.false_eq_true, if_false,
      if_true, A, C, ZMod.natCast_zmod_val]
    have he : (2 : ZMod d)^k * 2 * inv^(k+1) = 1 := by
      rw [←pow_succ, ←mul_pow, hi, one_pow]
    calc
      _ = 3*(x : ZMod d)+((x : ZMod d)*(x.gcdA y : ZMod d)+
              (y : ZMod d)*(x.gcdB y : ZMod d))*2*E := by ring
      _ = _ := by rw [←hbez]; dsimp [E]; rw [←mul_assoc, he]; ring
  have h0 := (first_hit_succ_iff x t).mp ht
  have hhit : FirstHit N (t+1) := by
    apply (first_hit_succ_iff _ _).mpr
    refine ⟨framed_nonpal v _ w hv hlen hf false false xs h0.1, ?_⟩
    rw [show N = packed (8^w) v false (false::xs) from rfl,
      common_step_frame v _ _ w hv hlen hf heq]
    apply first_hit_copy _ _ _ _ (show 0 < step x from lt_of_lt_of_le hx (Nat.le_add_right _ _)) _ h0.2
    simpa only [L, Function.iterate_succ_apply] using hL
  have hpos : 0 < N := by
    change 0 < x + _ + _
    omega
  obtain ⟨P,hP,hM,hT⟩ := first_hit_in_residue N (t+1) d 1 H hpos ⟨q,hq⟩ hhit
  exact ⟨P,hP,(by simpa only [one_mul] using hM : P ≡ N [MOD d]).trans hN,hT⟩

end OctalDelay
