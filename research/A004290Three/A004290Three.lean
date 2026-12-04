import FormalConjectures.OEIS.«4290»
import DecimalThree

/-! Exact small decimal multiples at distance three from a power of ten. -/

namespace A004290Three

open DecimalColumns DecimalThree

theorem ten_le (t : ℕ) : 10 ≤ 10^(t+1) := by
  rw [pow_succ]
  have : 0 < 10^t := by positivity
  omega

theorem only_multiple {h n : ℕ} (hh : 0 < h) (hb : Binary n) (hn : n < (10^h)^4)
    (hd : 10^h-3 ∣ n ∨ 10^h+3 ∣ n) : n=0 ∨ n=witness h := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  obtain ⟨w,hw,hv⟩ := represent hb hn
  have hx : value (10^w.length) w = n := by simpa [hw] using hv
  have hB : 3 ≤ 10^(t+1) := le_trans (by decide : 3≤10) (ten_le t)
  rcases hd with hd | hd
  · have hi : (10:ℤ)^(t+1)-3 ∣ n := by
      have hc : ((10^(t+1)-3:ℕ):ℤ) ∣ (n:ℤ) := by exact_mod_cast hd
      simpa [Nat.cast_sub hB] using hc
    have hc := unique_word w 3 (Or.inl rfl) (by omega)
      (by rw [hx,hw]; exact hi)
    rw [hx,hw] at hc
    exact hc
  · have hi : (10:ℤ)^(t+1)+3 ∣ n := by exact_mod_cast hd
    have hc := unique_word w (-3) (Or.inr rfl) (by omega)
      (by rw [hx,hw]; simpa using hi)
    rw [hx,hw] at hc
    exact hc

theorem value_lt (w : List Col) : value (10^w.length) w < (10^w.length)^4 := by
  let B := 10^w.length
  have hl (f : Col → Bool) : row f w < B := by
    have := row_bound f w
    dsimp only [B]; omega
  have add {x y k : ℕ} (hx : x<B) (hy : y<k) : x+B*y < B*k := by
    calc
      x+B*y < B+B*y := by omega
      _ = B*(y+1) := by ring
      _ ≤ B*k := Nat.mul_le_mul_left B hy
  have hc := add (hl Col.c) (hl Col.d)
  have hb := add (hl Col.b) hc
  have ha := add (hl Col.a) hb
  change row Col.a w + B*(row Col.b w + B*(row Col.c w + B*row Col.d w)) < B^4
  rw [show B^4=B*(B*(B*B)) by ring]
  exact ha

theorem witness_properties (t : ℕ) : 0 < witness (t+1) ∧ Binary (witness (t+1)) ∧
    witness (t+1) < (10^(t+1))^4 ∧
    (10^(t+1)-3)*(10^(t+1)+3) ∣ witness (t+1) := by
  let w := first :: List.replicate t rest
  have hw : w.length=t+1 := by simp [w]
  have hc : value (10^(t+1)) w = witness (t+1) := candidate t
  refine ⟨?_,?_,?_,?_⟩
  · rw [←hc]; simp [w,value,row,row_replicate,first,rest]
  · simpa only [hw,hc] using value_binary w
  · simpa only [hw,hc] using value_lt w
  · rw [witness,factor]; exact dvd_mul_right _ _

theorem least_of_divisibility {h n : ℕ} (hh : 0<h)
    (hd : 10^h-3 ∣ n ∨ 10^h+3 ∣ n) (hn : n ∣ witness h) :
    OeisA4290.a n = witness h := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  obtain ⟨hp,hb,hl,_⟩ := witness_properties t
  refine (show IsLeast {m : ℕ | 0 < m ∧ n ∣ m ∧ Binary m} (witness (t+1)) from
    ⟨⟨hp,hn,hb⟩,?_⟩).csInf_eq
  intro x hx
  by_contra! hlt
  obtain ⟨hxpos,hm,hxbin⟩ := hx
  have he := only_multiple (by omega : 0<t+1) hxbin (lt_trans hlt hl)
    (hd.imp (fun u => u.trans hm) (fun u => u.trans hm))
  omega

theorem common_minimum {h : ℕ} (hh : 0<h) :
    OeisA4290.a (10^h-3) = witness h ∧
    OeisA4290.a (10^h+3) = witness h ∧
    OeisA4290.a ((10^h)^2-9) = witness h := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  have hw := (witness_properties t).2.2.2
  have ha := dvd_mul_right (10^(t+1)-3) (10^(t+1)+3)
  have hb := dvd_mul_left (10^(t+1)+3) (10^(t+1)-3)
  refine ⟨least_of_divisibility (by omega) (Or.inl dvd_rfl) (ha.trans hw),
    least_of_divisibility (by omega) (Or.inr dvd_rfl) (hb.trans hw),?_⟩
  rw [factor]
  exact least_of_divisibility (by omega) (Or.inl ha) hw

theorem explicit_formula {h : ℕ} (hh : 0<h) :
    witness h = ((10^h)^2-9)*((10^h)^2-1)/9 := by
  let B := 10^h
  have hB : 10 ≤ B := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
    exact ten_le t
  have h9 : 9 ≤ B^2 := by nlinarith
  have h1 : 1 ≤ B^2 := by omega
  change (B^2-9)*((B+1)*rep h) = (B^2-9)*(B^2-1)/9
  apply Nat.eq_div_of_mul_eq_right (by decide : 9≠0)
  zify [h9,h1]
  have hr : (9:ℤ)*(rep h:ℤ)+1 = (B:ℤ) := by exact_mod_cast nine_rep h
  linear_combination ((B:ℤ)^2-9)*((B:ℤ)+1)*hr

end A004290Three
