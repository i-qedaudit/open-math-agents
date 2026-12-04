import A004290Three

/-! Strict comparisons with the record candidate in OEIS A004290. -/

namespace A004290Record

open DecimalColumns DecimalCarry DecimalThree A004290Three

def spaced (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 1+B*spaced B j

theorem spaced_congruence (B j : ℕ) : (B:ℤ)-1 ∣ (spaced B j:ℤ)-j := by
  induction j with
  | zero => simp [spaced]
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨(spaced B j:ℤ)+k,?_⟩
    simp only [spaced,Nat.cast_add,Nat.cast_mul,Nat.cast_succ]
    linear_combination hk

theorem spaced_word {h : ℕ} (hh : 0<h) (j : ℕ) : Word (h*j) (spaced (10^h) j) := by
  have h1 : Word h 1 := word_of_binary (by unfold Binary; decide) (by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
    have := ten_le t
    omega)
  induction j with
  | zero => simp [spaced,Word]
  | succ j ih => simpa [Nat.mul_succ,add_comm,spaced] using combine h1 ih

theorem endpoint_exists (t : ℕ) :
    ({m : ℕ | 0 < m ∧ 10^(t+1)-1 ∣ m ∧ Binary m} : Set ℕ).Nonempty := by
  let B := 10^(t+1)
  have hB : 10 ≤ B := ten_le t
  let n := B-1
  have hn : 0<n := by dsimp [n]; omega
  have hcast : (n:ℤ)=(B:ℤ)-1 := by dsimp [n]; omega
  have hm := spaced_congruence B n
  rw [←hcast] at hm
  have dvd : (n:ℤ) ∣ spaced B n := by simpa using dvd_add hm (dvd_refl (n:ℤ))
  refine ⟨spaced B n,?_,by exact_mod_cast dvd,binary_of_word (spaced_word (by omega : 0<t+1) n)⟩
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [hu,spaced]; omega

theorem endpoint_lower {h : ℕ} (hh : 0<h) : (10^h)^4 ≤ OeisA4290.a (10^h-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  let B := 10^(t+1)
  have hB : 10 ≤ B := ten_le t
  let x := OeisA4290.a (B-1)
  have hx : 0<x ∧ B-1 ∣ x ∧ Binary x := Nat.sInf_mem (endpoint_exists t)
  by_contra! small
  obtain ⟨w,hw,hv⟩ := represent hx.2.2 small
  have hcast : ((B-1:ℕ):ℤ)=(B:ℤ)-1 := by omega
  have hd : (B:ℤ)-1 ∣ value B w := by
    rw [←hcast,hv]
    exact_mod_cast hx.2.1
  have hfold := fold_dvd B 1 w hd
  rw [folded_rows] at hfold
  simp only [one_mul] at hfold
  have hr (f : Col → Bool) : 9*row f w+1 ≤ B := by simpa [hw] using row_bound f w
  have ha := hr Col.a
  have hb := hr Col.b
  have hc := hr Col.c
  have he := hr Col.d
  have hpos : 0 < row Col.a w + (row Col.b w + (row Col.c w + row Col.d w)) := by
    by_contra! h0
    have za : row Col.a w=0 := by omega
    have zb : row Col.b w=0 := by omega
    have zc : row Col.c w=0 := by omega
    have zd : row Col.d w=0 := by omega
    have hz : value B w=0 := by simp [value,za,zb,zc,zd]
    have hx0 : x=0 := hv.symm.trans hz
    omega
  have hn : B-1 ∣ row Col.a w + (row Col.b w + (row Col.c w + row Col.d w)) := by
    rw [←hcast] at hfold
    exact_mod_cast hfold
  have := Nat.le_of_dvd hpos hn
  omega

theorem relative_record {h k n : ℕ} (hh : 0<h) (hk : h≤k)
    (hd : 10^h-3 ∣ n ∨ 10^h+3 ∣ n) (hn : n ∣ witness h) :
    OeisA4290.a n < OeisA4290.a (10^k-1) := by
  rw [least_of_divisibility hh hd hn]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  have hlt := (witness_properties t).2.2.1
  have hpow : (10:ℕ)^(t+1) ≤ 10^k := Nat.pow_le_pow_right (by decide) hk
  exact lt_of_lt_of_le hlt ((Nat.pow_le_pow_left hpow 4).trans (endpoint_lower (by omega)))

end A004290Record
