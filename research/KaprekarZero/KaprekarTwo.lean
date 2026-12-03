import KaprekarWidth

/-! Arithmetic of the two-digit zero basin and the leading-zero cycle. -/
namespace KaprekarTwo
open KaprekarWidth KaprekarDigits

def word (B d : ℤ) : List ℤ := if d=0 then [0,0] else [B-d,d-1]
def gap (B d : ℤ) : ℤ := if d=0 then 0 else |B+1-2*d|

private theorem sorted_two {B x y l r : ℤ} (hb : 2≤B) (v : valid B [x,y])
    (p : [x,y].Perm [l,r]) (lt : l<r) :
    fixed B [x,y]=word B (r-l) := by
  have hp : Peel [l,r] [r-l] 0 := Peel.wrap l r lt (Peel.flat 0 0)
  have ord : [l,r].Pairwise (·≤·) := by simp [lt.le]
  rw [fixed_of_peel hb v p ord hp (b:=r-l) (u:=[]) rfl,word,if_neg (by omega)]
  rfl

theorem two_digits {B x y : ℤ} (hb : 2≤B) (v : valid B [x,y]) :
    fixed B [x,y]=word B |x-y| := by
  rcases lt_trichotomy x y with xy|rfl|yx
  · rw [abs_of_neg (by omega : x-y<0),neg_sub]
    exact sorted_two hb v .rfl xy
  · simpa [word] using flat_fixed hb x 2
  · rw [abs_of_nonneg (by omega : 0≤x-y)]
    exact sorted_two hb v (List.Perm.swap _ _ _) yx

theorem gap_bounds {B d : ℤ} (hb : 2≤B) (hd : 0≤d ∧ d<B) : 0≤gap B d ∧ gap B d<B := by
  unfold gap
  split
  · omega
  · exact ⟨abs_nonneg _,abs_lt.mpr (by omega)⟩

private theorem iter_bounds {B d : ℤ} (hb : 2≤B) (hd : 0≤d ∧ d<B) (k : ℕ) :
    0≤(gap B)^[k] d ∧ (gap B)^[k] d<B := by
  induction k with
  | zero => exact hd
  | succ k ih => rw [Function.iterate_succ_apply']; exact gap_bounds hb ih

theorem word_step {B d : ℤ} (hb : 2≤B) (hd : 0≤d ∧ d<B) :
    fixed B (word B d)=word B (gap B d) := by
  by_cases h : d=0
  · subst d
    simpa [word,gap] using flat_fixed hb 0 2
  · rw [word,if_neg h,two_digits hb,gap,if_neg h,show (B-d)-(d-1)=B+1-2*d by ring]
    simp [valid]
    omega

private theorem word_iter {B d : ℤ} (hb : 2≤B) (hd : 0≤d ∧ d<B) (k : ℕ) :
    (fixed B)^[k] (word B d)=word B ((gap B)^[k] d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,word_step hb (iter_bounds hb hd k)]

/-- Congruence up to sign modulo m. -/
def signed (m a b : ℤ) := a ≡ b [ZMOD m] ∨ a ≡ -b [ZMOD m]

private theorem signed_symm {m a b : ℤ} (h : signed m a b) : signed m b a := by
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by simpa using h.neg.symm)

private theorem signed_trans {m a b c : ℤ} (h : signed m a b) (g : signed m b c) :
    signed m a c := by
  rcases h with h|h <;> rcases g with g|g
  · exact Or.inl (h.trans g)
  · exact Or.inr (h.trans g)
  · exact Or.inr (h.trans g.neg)
  · exact Or.inl (by simpa using h.trans g.neg)

private theorem signed_mul {m a b : ℤ} (k : ℤ) (h : signed m a b) : signed m (k*a) (k*b) := by
  rcases h with h|h
  · exact Or.inl (h.mul_left k)
  · exact Or.inr (by simpa using h.mul_left k)

theorem gap_signed (B d : ℤ) : signed (B+1) (gap B d) (2*d) := by
  by_cases h : d=0
  · subst d
    exact Or.inl (by simp [gap])
  rw [gap,if_neg h]
  rcases le_or_gt 0 (B+1-2*d) with pos|neg
  · rw [abs_of_nonneg pos]
    exact Or.inr (by rw [sub_eq_add_neg]; simp)
  · rw [abs_of_neg neg,neg_sub]
    exact Or.inl (by simp)

theorem iterate_signed (B d : ℤ) (k : ℕ) : signed (B+1) ((gap B)^[k] d) (2^k*d) := by
  induction k with
  | zero => exact Or.inl (by simp)
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    simpa only [mul_assoc] using signed_trans (gap_signed B _) (signed_mul 2 ih)

private theorem signed_one {B d : ℤ} (hb : 2≤B) (hd : 0≤d ∧ d<B) :
    signed (B+1) d 1 ↔ d=1 := by
  constructor
  · rintro (e|e)
    · change d%(B+1)=1%(B+1) at e
      simpa [Int.emod_eq_of_lt hd.1 (by omega : d<B+1),
        Int.emod_eq_of_lt (by decide : (0:ℤ)≤1) (by omega : 1<B+1)] using e
    · have z : (d+1)%(B+1)=0 := by simpa [Int.ModEq] using e.add_right 1
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at z
      omega
  · rintro rfl
    exact Or.inl .rfl

private theorem signed_zero {B d : ℤ} (hd : 0≤d ∧ d<B) : signed (B+1) d 0 ↔ d=0 := by
  simp [signed,Int.ModEq,Int.emod_eq_of_lt hd.1 (by omega : d<B+1)]

theorem iterate_one {B d : ℤ} (hb : 2≤B) (hd : 0≤d ∧ d<B) (k : ℕ) :
    (gap B)^[k] d=1 ↔ signed (B+1) (2^k*d) 1 := by
  have h := iterate_signed B d k
  rw [← signed_one hb (iter_bounds hb hd k)]
  exact ⟨signed_trans (signed_symm h),signed_trans h⟩

theorem iterate_zero {B d : ℤ} (hb : 2≤B) (hd : 0≤d ∧ d<B) (k : ℕ) :
    (gap B)^[k] d=0 ↔ B+1 ∣ 2^k*d := by
  have h := iterate_signed B d k
  rw [← signed_zero (iter_bounds hb hd k),← Int.modEq_zero_iff_dvd]
  have e : signed (B+1) (2^k*d) 0 ↔ 2^k*d ≡ 0 [ZMOD B+1] := by simp [signed]
  rw [← e]
  exact ⟨signed_trans (signed_symm h),signed_trans h⟩

private theorem eq_word_one {B d : ℤ} (hb : 2≤B) : word B d=word B 1 ↔ d=1 := by
  by_cases h : d=0
  · simp [word,h]
    omega
  · simp [word,h]
    omega

/-- The complete set of return times of the sole possible positive two-digit leading-zero word. -/
theorem return_times {B : ℤ} (hb : 2≤B) (k : ℕ) :
    (fixed B)^[k] (shortWord B 0)=shortWord B 0 ↔ signed (B+1) (2^k) 1 := by
  have e : shortWord B 0=word B 1 := by simp [shortWord,word]
  rw [e,word_iter hb (by omega),eq_word_one hb,iterate_one hb (by omega),mul_one]

theorem periodic_iff_even (b : ℕ) (hb : 2≤b) :
    (∃ k : ℕ, 0<k ∧ (fixed b)^[k] (shortWord b 0)=shortWord b 0) ↔ Even b := by
  have hB : 2≤(b:ℤ) := by exact_mod_cast hb
  constructor
  · rintro ⟨k,hk,period⟩
    by_contra h
    have m : (2:ℤ)∣(b:ℤ)+1 := by
      have := Nat.not_even_iff_odd.mp h
      obtain ⟨j,hj⟩ := this
      exact ⟨j+1,by omega⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have z : (2:ℤ)^(k+1) ≡ 0 [ZMOD 2] := Int.modEq_zero_iff_dvd.mpr ⟨2^k,pow_succ' _ _⟩
    rcases (return_times hB _).mp period with e|e
    · have f := z.symm.trans (e.of_dvd m)
      norm_num [Int.ModEq] at f
    · have f := z.symm.trans (e.of_dvd m)
      norm_num [Int.ModEq] at f
  · rintro ⟨j,hj⟩
    refine ⟨(b+1).totient,Nat.totient_pos.mpr (by omega),(return_times hB _).mpr (Or.inl ?_)⟩
    have co : Nat.Coprime 2 (b+1) := Nat.coprime_two_left.mpr ⟨j,by omega⟩
    simpa using Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_totient co)


private def dies (B : ℤ) (w : List ℤ) := ∃ k : ℕ, (ordinary B)^[k] w=[]

private theorem dies_step (B : ℤ) (w : List ℤ) : dies B w ↔ dies B (ordinary B w) := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', h]
    rfl
  · rintro ⟨k,h⟩
    exact ⟨k+1,by rwa [Function.iterate_succ_apply]⟩

private theorem trim_word_far (B d : ℤ) (hd : 2≤d) : trim (word B d)=word B d := by
  simp [word,trim,show d≠0 by omega,show d-1≠0 by omega]

private theorem terminal_word {B d : ℤ} (hb : 2≤B) (hd : d=0 ∨ d=1) :
    dies B (trim (word B d)) := by
  rcases hd with rfl|rfl
  · exact ⟨0,rfl⟩
  · refine ⟨1,?_⟩
    have t : trim (word B 1)=[B-1] := by simp [word,trim,show B-1≠0 by omega]
    change ordinary B (trim (word B 1))=[]
    rw [t,ordinary,show [B-1]=List.replicate 1 (B-1) by rfl,flat_fixed hb]
    rfl

private theorem word_zero_reach {B d : ℤ} (hb : 2≤B) (hd : 0≤d ∧ d<B) :
    dies B (trim (word B d)) ↔ ∃ k : ℕ, (gap B)^[k] d=0 ∨ (gap B)^[k] d=1 := by
  constructor
  · rintro ⟨k,arrived⟩
    by_contra miss
    have far (i : ℕ) : 2≤(gap B)^[i] d := by
      have bd := iter_bounds hb hd i
      have h : ¬((gap B)^[i] d=0 ∨ (gap B)^[i] d=1) := fun h => miss ⟨i,h⟩
      omega
    have trace (i : ℕ) : (ordinary B)^[i] (trim (word B d))=word B ((gap B)^[i] d) := by
      induction i with
      | zero => exact trim_word_far B d (far 0)
      | succ i ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,ordinary,
          word_step hb (iter_bounds hb hd i)]
        exact trim_word_far B _ (by simpa only [Function.iterate_succ_apply'] using far (i+1))
    rw [trace] at arrived
    simp [word,show (gap B)^[k] d≠0 by have := far k; omega] at arrived
  · rintro ⟨k,h⟩
    induction k generalizing d with
    | zero => exact terminal_word hb h
    | succ k ih =>
      by_cases small : d=0 ∨ d=1
      · exact terminal_word hb small
      · have large : 2≤d := by omega
        apply (dies_step _ _).mpr
        rw [trim_word_far _ _ large,ordinary,word_step hb hd]
        apply ih (gap_bounds hb hd)
        simpa only [Function.iterate_succ_apply] using h

/-- A two-digit integer with digit gap d reaches ordinary zero exactly when
some doubled residue 2^k d is 0, 1 or -1 modulo B+1. -/
theorem two_zero_basin {B x y : ℤ} (hb : 2≤B) (v : valid B [x,y]) :
    (∃ i : ℕ, (ordinary B)^[i] [x,y]=[]) ↔
    ∃ k : ℕ, B+1 ∣ 2^k*|x-y| ∨ signed (B+1) (2^k*|x-y|) 1 := by
  have bx := v x (by simp)
  have by' := v y (by simp)
  have hd : 0≤|x-y| ∧ |x-y|<B := ⟨abs_nonneg _,abs_lt.mpr (by omega)⟩
  change dies B [x,y] ↔ _
  rw [dies_step,ordinary,two_digits hb v,word_zero_reach hb hd]
  simp only [iterate_zero hb hd,iterate_one hb hd]

end KaprekarTwo
