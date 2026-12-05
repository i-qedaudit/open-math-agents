import BalancedCuts

/-!
# Encoding a partition by omitting its longest block

Given the block widths and their sum after evaluation, the input can be
recovered from all digits outside a chosen block. Widths preserve leading
zeros, including those used to pad an input to a specified length.
-/

namespace DecimalCollapse.Encoding
open OMA.S_oeis_a293929

def readBlock (b : List ℕ) := Nat.ofDigits 10 b.reverse

private theorem read_pad (n : ℕ) (b : List ℕ) :
    readBlock (List.replicate n 0 ++ b) = readBlock b := by
  simp [readBlock, List.reverse_append, Nat.ofDigits_append_replicate_zero]

private theorem padded {x y k L : ℕ} (hx : x < 10^L) (hs : Step x y k) :
    ∃ bs : List (List ℕ), bs.flatten.length = L ∧ bs.length = k+1 ∧
      (∀ d ∈ bs.flatten, d < 10) ∧ readBlock bs.flatten = x ∧ (bs.map readBlock).sum = y := by
  obtain ⟨_, bs, hf, _, hn, hy⟩ := hs
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx
  cases bs with
  | nil => simp at hn
  | cons b bs =>
    let n := L - (Nat.digits 10 x).length
    let ds := (Nat.digits 10 x).reverse
    change b ++ bs.flatten = ds at hf
    have hp : ((List.replicate n 0 ++ b) :: bs).flatten = List.replicate n 0 ++ ds := by
      simp only [List.flatten_cons, List.append_assoc, hf]
    refine ⟨(List.replicate n 0 ++ b) :: bs, ?_, hn, ?_, ?_, ?_⟩
    · rw [hp]
      simp [n, ds, Nat.sub_add_cancel hlen]
    · intro d hd
      rw [hp, List.mem_append] at hd
      rcases hd with hd | hd
      · have := (List.mem_replicate.mp hd).2
        omega
      · exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hd)
    · rw [hp, read_pad]
      simp [readBlock, ds, Nat.ofDigits_digits]
    · change readBlock (List.replicate n 0 ++ b) + (bs.map readBlock).sum = y
      rw [read_pad]
      exact hy.symm

private def splitAtWidths : List ℕ → List ℕ → List (List ℕ)
  | [], _ => []
  | n :: ns, ds => ds.take n :: splitAtWidths ns (ds.drop n)

private theorem split_flatten (bs : List (List ℕ)) :
    splitAtWidths (bs.map List.length) bs.flatten = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [splitAtWidths, ih]

def decode (L j : ℕ) (widths : List ℕ) (y outside : ℕ) : ℕ :=
  let ds := (Nat.digitsAppend 10 widths.sum outside).reverse
  let bs := splitAtWidths widths ds
  let w := L-widths.sum
  let middle := (Nat.digitsAppend 10 w (y-(bs.map readBlock).sum)).reverse
  readBlock ((bs.take j).flatten ++ middle ++ (bs.drop j).flatten)

private theorem write_read (b : List ℕ) (h : ∀ d ∈ b, d < 10) :
    (Nat.digitsAppend 10 b.length (readBlock b)).reverse = b := by
  have hr := (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 10) b.length).1
    (show b.reverse ∈ {L : List ℕ | L.length = b.length ∧ ∀ d ∈ L, d < 10} from
      ⟨List.length_reverse, fun d hd => h _ (List.mem_reverse.mp hd)⟩)
  simpa [readBlock] using congrArg List.reverse hr

private theorem read_lt (b : List ℕ) (h : ∀ d ∈ b, d < 10) :
    readBlock b < 10^b.length := by
  simpa [readBlock] using Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
    (l := b.reverse) (fun d hd => h _ (List.mem_reverse.mp hd))

private theorem max_block (bs : List (List ℕ)) (h : bs ≠ []) :
    ∃ b ∈ bs, ∀ d ∈ bs, d.length ≤ b.length := by
  have hn : bs.toFinset.Nonempty := by
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨d, List.mem_toFinset.mpr hd⟩
  simpa using Finset.exists_max_image bs.toFinset List.length hn

private theorem sum_bound {α : Type} (bs : List α) (f : α → ℕ) (v : ℕ)
    (h : ∀ a ∈ bs, f a ≤ v) : (bs.map f).sum ≤ bs.length * v := by
  have := List.sum_le_card_nsmul (bs.map f) v (by simpa using h)
  simpa using this

/-- Every first step admits a code. The retained digit string has
`widths.sum` digits, and the omitted block is a longest one. -/
theorem encode_step {x y k L : ℕ} (hx : x < 10^L) (hs : Step x y k) :
    ∃ (j : ℕ) (widths : List ℕ) (u : ℕ), j ≤ k ∧ widths.length = k ∧
    widths.sum ≤ L ∧ L ≤ (k+1)*(L-widths.sum) ∧ u < 10^widths.sum ∧
    y < 10^(L-widths.sum+k) ∧ decode L j widths y u = x := by
  obtain ⟨bs, hL, hk, hd, hxv, hyv⟩ := padded hx hs
  obtain ⟨b, hb, hmax⟩ := max_block bs (by intro h; simp [h] at hk)
  have hLmax : L ≤ (k+1)*b.length := by
    rw [← hL, List.length_flatten, ← hk]
    exact sum_bound bs List.length _ hmax
  have hd' (c : List ℕ) (hc : c ∈ bs) : ∀ d ∈ c, d < 10 :=
    fun d hm => hd d (List.mem_flatten.mpr ⟨c,hc,hm⟩)
  have hbpow : ∀ c ∈ bs, readBlock c ≤ 10^b.length-1 := by
    intro c hc
    have hlt := (read_lt c (hd' c hc)).trans_le (Nat.pow_le_pow_right (by decide) (hmax _ hc))
    omega
  have hsy := sum_bound bs readBlock _ hbpow
  rw [hyv, hk] at hsy
  have hpow : 0 < 10^b.length := by positivity
  have hylt : y < (k+1)*10^b.length := by
    exact hsy.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos k))
  have htwo : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have hnk := htwo.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 10) k)
  have hybound : y < 10^(b.length+k) := by
    calc y < (k+1)*10^b.length := hylt
      _ ≤ 10^k*10^b.length := Nat.mul_le_mul_right _ hnk
      _ = _ := by rw [pow_add, Nat.mul_comm]
  have hdb := hd' b hb
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hb
  let rest := pre ++ post
  let widths := rest.map List.length
  have hwidth : rest.flatten.length = widths.sum := List.length_flatten
  have hw : widths.sum+b.length = L := by
    rw [← hwidth, ← hL]
    simp [rest, Nat.add_left_comm, Nat.add_comm]
  have hmid : L-widths.sum = b.length := by omega
  have hlength : widths.length = k := by
    simp [widths, rest] at hk ⊢
    omega
  have hdr : ∀ d ∈ rest.flatten, d < 10 := by
    intro d hm
    apply hd d
    simp [rest] at hm
    simp
    grind
  let u := readBlock rest.flatten
  have hrep : (Nat.digitsAppend 10 widths.sum u).reverse = rest.flatten :=
    hwidth ▸ write_read rest.flatten hdr
  have hsum : y - (rest.map readBlock).sum = readBlock b := by
    simp [rest] at hyv ⊢
    omega
  refine ⟨pre.length, widths, u, ?_, hlength, by omega, hmid ▸ hLmax,
    hwidth ▸ read_lt rest.flatten hdr, hmid ▸ hybound, ?_⟩
  · simp [widths, rest] at hlength
    omega
  · have hsplit : splitAtWidths widths rest.flatten = rest := split_flatten rest
    simp only [decode, hrep, hsplit, hmid, hsum, write_read b hdb]
    simpa [rest, List.append_assoc] using hxv

end DecimalCollapse.Encoding
