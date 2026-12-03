import KaprekarTwo

/-! Relate fixed-width digit subtraction with trimming to the map on natural numbers. -/
namespace KaprekarNatural
open KaprekarWidth KaprekarDigits

def digits (b x : ℕ) : List ℤ := (b.digits x).map fun d : ℕ => (d : ℤ)

theorem valid_digits {b : ℕ} (hb : 2≤b) (x : ℕ) : valid b (digits b x) := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
  have lt := Nat.digits_lt_base (by omega : 1<b) hi
  omega

private theorem digit_roundtrip {B : ℤ} (w : List ℤ) (v : valid B w) :
    (w.map Int.toNat).map (fun d : ℕ => (d:ℤ))=w := by
  induction w with
  | nil => rfl
  | cons d l ih =>
    have nonneg := (v d (by simp)).1
    have rest := ih (fun x hx => v x (by simp [hx]))
    simp [Int.toNat_of_nonneg nonneg,rest]

private theorem normalized {b : ℕ} (hb : 2≤b) (w : List ℤ) (v : valid b w) :
    digits b (Nat.ofDigits b (w.map Int.toNat))=trim w := by
  induction w using List.reverseRecOn with
  | nil => simp [digits,trim]
  | append_singleton l a ih =>
    have va := v a (by simp)
    have vl : valid b l := fun d h => v d (by simp [h])
    by_cases h : a=0
    · subst a
      simpa [trim,Nat.ofDigits_append_zero] using ih vl
    · have top : a.toNat≠0 := by omega
      have low : ∀ d ∈ (l++[a]).map Int.toNat, d < b := by
        intro d hd
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
        have bound := v u hu
        omega
      have last : ∀ e : (l++[a]).map Int.toNat ≠ [], ((l++[a]).map Int.toNat).getLast e≠0 := by
        simpa [List.getLast_concat] using (fun _ : l.map Int.toNat ++ [a.toNat] ≠ [] => top)
      rw [digits,Nat.digits_ofDigits b (by omega) _ low last,digit_roundtrip _ v]
      simp [trim,h]

private theorem value_zeros (B : ℤ) (n : ℕ) : value B (List.replicate n 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

private theorem value_fixed {B : ℤ} (hb : 2≤B) (w : List ℤ) (v : valid B w) :
    value B (fixed B w)=value B (sorted w)-value B (sorted w).reverse := by
  generalize eq : fixed B w = out
  have perm : (sorted w).Perm w := List.perm_insertionSort _ _
  have order : (sorted w).Pairwise (·≤·) := List.pairwise_insertionSort _ _
  have desc := eq ▸ describe hb w v
  cases desc with
  | flat j n p =>
    have flat := List.perm_replicate.mp (perm.trans p)
    rw [flat,List.reverse_replicate,sub_self]
    exact value_zeros B n
  | sub s p ord a b t u z hp rev =>
    have same := (perm.trans p).eq_of_pairwise' order ord
    rw [same,ordinary_subtraction B hp rev]

/-- The executable variable-width word map agrees with ordinary subtraction on natural numbers. -/
theorem natural_step {b : ℕ} (hb : 2≤b) (x : ℕ) :
    digits b (step b x)=ordinary b (digits b x) := by
  let w := digits b x
  let out := fixed b w
  have hB : 2≤(b:ℤ) := by omega
  have v := valid_digits hb x
  have vo := fixed_valid hB w
  have h := ofDigits_eq_value b (out.map Int.toNat)
  rw [digit_roundtrip out vo,value_fixed hB w v] at h
  let sortedNat := sortedDigits b x
  have ps : ((sortedNat.map fun d : ℕ => (d:ℤ))).Perm w := (List.mergeSort_perm _ _).map _
  have ps' : (sorted w).Perm w := List.perm_insertionSort _ _
  have ord : (sorted w).Pairwise (·≤·) := List.pairwise_insertionSort _ _
  have eq : sorted w=sortedNat.map fun d : ℕ => (d:ℤ) :=
    (ps'.trans ps.symm).eq_of_pairwise' ord (sortedDigits_ordered b x)
  have forward := ofDigits_eq_value b sortedNat
  have reverse := ofDigits_eq_value b sortedNat.reverse
  rw [List.map_reverse] at reverse
  rw [eq,← forward,← reverse] at h
  have num : step b x=Nat.ofDigits b (out.map Int.toNat) := by
    change Nat.ofDigits b sortedNat - Nat.ofDigits b sortedNat.reverse=_
    omega
  exact (congrArg (digits b) num).trans (normalized hb out vo)

theorem iterates {b : ℕ} (hb : 2≤b) (x k : ℕ) :
    digits b ((step b)^[k] x)=(ordinary b)^[k] (digits b x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',natural_step hb,ih]

private theorem zero_iff (b x : ℕ) : digits b x=[] ↔ x=0 := by
  simp [digits,Nat.digits_eq_nil_iff_eq_zero]

/-- The full zero basin on actual natural numbers of length at least three, including ternary width three. -/
theorem natural_zero_basin (b x : ℕ) (hb : 2≤b) (len : 3≤(b.digits x).length) :
    (∃ k : ℕ, (step b)^[k] x=0) ↔ (b=3 ∧ (b.digits x).length=3) ∨ near (digits b x) := by
  have ln : (digits b x).length=(b.digits x).length := List.length_map _
  have orbit : (∃ k : ℕ, (step b)^[k] x=0) ↔ ∃ k : ℕ, (ordinary b)^[k] (digits b x)=[] := by
    simp only [← iterates hb,zero_iff]
  rw [orbit]
  by_cases ex : b=3 ∧ (b.digits x).length=3
  · obtain ⟨rfl,sz⟩ := ex
    exact ⟨fun _ => Or.inl ⟨rfl,sz⟩,fun _ => ⟨3,ternary_three _ (valid_digits hb x) (by omega)⟩⟩
  · rw [zero_basin (by exact_mod_cast hb) _ (valid_digits hb x) (by omega) (by omega)]
    simp [ex]

/-- The two-digit arithmetic criterion for the ordinary map on natural numbers. -/
theorem natural_two_zero_basin (b x : ℕ) (hb : 2≤b) {l r : ℤ} (hw : digits b x=[l,r]) :
    (∃ i : ℕ, (step b)^[i] x=0) ↔
    ∃ k : ℕ, (b:ℤ)+1 ∣ 2^k*|l-r| ∨ KaprekarTwo.signed ((b:ℤ)+1) (2^k*|l-r|) 1 := by
  have hB : 2≤(b:ℤ) := by omega
  rw [← KaprekarTwo.two_zero_basin hB (hw ▸ valid_digits hb x),← hw]
  simp only [← iterates hb,zero_iff]


/-- A positive periodic word of width n whose first written digit is zero. -/
def leadingCycle (b n : ℕ) := ∃ w : List ℤ, valid b w ∧ w.length=n ∧
  w≠List.replicate n 0 ∧ trim w≠w ∧ ∃ k : ℕ, 0<k ∧ (fixed b)^[k] w=w

theorem cycle_word {b : ℕ} (hb : 2≤b) {w : List ℤ} (v : valid b w)
    (nz : w≠List.replicate w.length 0) (los : trim w≠w) {k : ℕ}
    (pos : 0<k) (period : (fixed b)^[k] w=w) :
    ∃ z, w=shortWord b z ∧ w.length=z+2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  rw [Function.iterate_succ_apply'] at period
  have hB : 2≤(b:ℤ) := by omega
  rcases leading_shape hB _ (iter_valid hB v k) (by rwa [period]) with zero|⟨z,short⟩
  · rw [period,iter_width] at zero
    exact (nz zero).elim
  · rw [period] at short
    exact ⟨z,short,by rw [short]; simp [shortWord]⟩

private theorem short_cycle {b z : ℕ} (hb : 2≤b)
    (ret : ∃ k : ℕ, 0<k ∧ (fixed b)^[k] (shortWord b z)=shortWord b z) :
    leadingCycle b (z+2) := by
  have hB : 2≤(b:ℤ) := by omega
  refine ⟨shortWord b z,?_,by simp [shortWord],?_,?_,ret⟩
  · intro d hd
    simp [shortWord] at hd
    rcases hd with h|h <;> omega
  · intro same
    have member : (b:ℤ)-1 ∈ shortWord b z := by simp [shortWord]
    rw [same] at member
    have := List.eq_of_mem_replicate member
    omega
  · intro same
    have lengths := congrArg List.length same
    rw [trim_short hB] at lengths
    simp [shortWord] at lengths

/-- Complete classification of positive leading-zero cycles for every base and width at least two. -/
theorem classify_leading_cycles (b n : ℕ) (hb : 2≤b) (hn : 2≤n) :
    leadingCycle b n ↔ b=2 ∨ (b=3 ∧ n=3) ∨ (n=2 ∧ Even b) := by
  constructor
  · rintro ⟨w,v,width,nz,los,k,pos,period⟩
    by_cases two : n=2
    · obtain ⟨z,short,len⟩ := cycle_word hb v (by simpa [width] using nz) los pos period
      have z₀ : z=0 := by omega
      rw [short,z₀] at period
      exact Or.inr (Or.inr ⟨two,(KaprekarTwo.periodic_iff_even b hb).mp ⟨k,pos,period⟩⟩)
    · by_cases bin : b=2
      · exact Or.inl bin
      · by_cases ter : b=3 ∧ n=3
        · exact Or.inr (Or.inl ter)
        · exact (los (no_leading_cycle (by omega : 3≤(b:ℤ)) w v (by omega) (by omega)
            (by simpa [width] using nz) pos period)).elim
  · rintro (rfl|⟨rfl,rfl⟩|⟨rfl,even⟩)
    · have e : n=(n-2)+2 := by omega
      rw [e]
      exact short_cycle (by decide) ⟨1,by decide,binary_cycle _⟩
    · apply short_cycle (z:=1) (by decide)
      exact ⟨2,by decide,by decide +kernel⟩
    · exact short_cycle (z:=0) hb ((KaprekarTwo.periodic_iff_even b hb).mpr even)

end KaprekarNatural
