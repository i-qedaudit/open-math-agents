import KaprekarFiberSizes

/-! Positional evaluation identifies the ordinary word fiber with actual integer subtraction results. -/
namespace KaprekarFiberIntegers
open KaprekarFiberWords KaprekarFiberHistogram KaprekarFiberSizes KaprekarImageCodes
open KaprekarWidth KaprekarDigits KaprekarNatural KaprekarHistograms

def number (b : ℕ) (y : List ℤ) := Nat.ofDigits b (y.map Int.toNat)
def integerFiber (b w : ℕ) (h : Hist b) :=
  {m : ℕ | (∃ n : ℕ, (b.digits n).length=w ∧ step b n=m) ∧ encode b m=h}

private theorem ew {b w : ℕ} (hb : 2≤b) {y : List ℤ} (h : y∈outputs b w) :
    valid b y ∧ y.length=w := by
  obtain ⟨v,_,sz,rfl⟩ := h
  exact ⟨fixed_valid (by exact_mod_cast hb) _,(fixed_length ..).trans sz⟩

private theorem num_trim (b : ℕ) (y : List ℤ) : number b (trim y)=number b y := by
  induction y using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    by_cases z : a=0
    · subst a; simpa [number,trim,Nat.ofDigits_append_zero] using ih
    · simp [trim,z]

private theorem decode_step {b : ℕ} (hb : 2≤b) (n : ℕ) :
    number b (fixed b (digits b n))=step b n := by
  rw [← num_trim]
  change number b (ordinary b (digits b n))=_
  rw [← natural_step hb]
  simp [number,digits,List.map_map,Function.comp_def,Nat.ofDigits_digits]

private theorem numeral {b : ℕ} (hb : 2≤b) (v : List ℤ) (vv : valid b v)
    (top : ∀ he : v ≠ [], v.getLast he ≠ 0) : ∃ n, digits b n=v := by
  refine ⟨Nat.ofDigits b (v.map Int.toNat),?_⟩
  have small : ∀ d∈v.map Int.toNat, d<b := by
    intro d hd; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd; have := vv a ha; omega
  have last : ∀ he : v.map Int.toNat ≠ [], (v.map Int.toNat).getLast he ≠ 0 := by
    intro he
    have h : v≠[] := by simpa using he
    have pos := top h
    have bound := vv _ (List.getLast_mem h)
    rw [List.getLast_map]
    omega
  rw [digits,Nat.digits_ofDigits _ (by omega) _ small last,List.map_map]
  exact (List.map_congr_left (g:=id) (fun a ha => Int.toNat_of_nonneg (vv a ha).1)).trans (List.map_id _)


private theorem source {b w : ℕ} (hb : 2≤b) {y : List ℤ} (hy : y∈outputs b w) :
    ∃ n : ℕ, (b.digits n).length=w ∧ fixed b (digits b n)=y := by
  obtain ⟨v,vv,sz,rfl⟩ := hy
  have produce {l : List ℤ} (size : l.length=w) (num : ∃ n, digits b n=l)
      (same : fixed b l=fixed b v) : ∃ n : ℕ, (b.digits n).length=w ∧ fixed b (digits b n)=fixed b v := by
    obtain ⟨n,hn⟩ := num
    exact ⟨n,by simpa [digits,size] using congrArg List.length hn,hn ▸ same⟩
  by_cases nz : ∃ a∈v,a≠0
  · obtain ⟨a,ha,ne⟩ := nz
    obtain ⟨l,t,rfl⟩ := List.append_of_mem ha
    let s := (l++t)++[a]
    have perm : (l++a::t).Perm s := by
      simpa only [s,List.append_assoc,List.append_nil] using (List.perm_middle (l₁:=t) (l₂:=[]) (a:=a)).symm.append_left l
    have vs : valid b s := fun j hj => vv _ (perm.mem_iff.mpr hj)
    exact produce (perm.length_eq.symm.trans sz) (numeral hb s vs (by simp [s,ne]))
      (same_fixed vs vv ((perm_iff vs vv).mp perm.symm))
  · have flat : v=List.replicate w 0 := by rw [← sz]; apply List.eq_replicate_length.mpr; simpa using nz
    let s := List.replicate w (1:ℤ)
    have vs : valid b s := fun d hd => by have := List.eq_of_mem_replicate hd; omega
    exact produce (by simp [s]) (numeral hb s vs (by simp [s]))
      (by simp [s,flat,flat_fixed (by exact_mod_cast hb : 2≤(b:ℤ))])

theorem positional_injective {b : ℕ} (hb : 2≤b) (w : ℕ) :
    Set.InjOn (number b) (outputs b w) := by
  intro x hx y hy eq
  have nat_ok {v} (hv : v∈outputs b w) :
      (v.map Int.toNat).length=w ∧ ∀ j∈v.map Int.toNat,j<b := by
    obtain ⟨valid,size⟩ := ew hb hv
    exact ⟨by simpa using size,fun j hj => by obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hj; have := valid d hd; omega⟩
  have e := Nat.injOn_ofDigits (by omega : 1<b) w (nat_ok hx) (nat_ok hy) eq
  have back {v} (hv : v∈outputs b w) : (v.map Int.toNat).map (Nat.cast : ℕ → ℤ)=v := by
    rw [List.map_map]
    exact (List.map_congr_left (g:=id) (fun d hd => Int.toNat_of_nonneg ((ew hb hv).1 d hd).1)).trans (List.map_id _)
  exact (back hx).symm.trans ((congrArg (List.map (Nat.cast : ℕ → ℤ)) e).trans (back hy))

theorem positional_bijection {b : ℕ} (hb : 2≤b) (w : ℕ) (h : Hist b) :
    Set.BijOn (number b) (fiber b false w h) (integerFiber b w h) := by
  refine ⟨?_,(positional_injective hb w).mono (fun _ hy => hy.1),?_⟩
  · intro y hy
    obtain ⟨n,sz,eq⟩ := source hb hy.1
    have num : number b y=step b n := eq ▸ decode_step hb n
    refine ⟨⟨n,sz,num.symm⟩,?_⟩
    simpa only [num,encode,natural_step hb,ordinary,eq] using (show hist b (trim y)=h from hy.2)
  · rintro m ⟨⟨n,sz,rfl⟩,freq⟩
    refine ⟨fixed b (digits b n),⟨⟨digits b n,valid_digits hb n,(List.length_map _).trans sz,rfl⟩,?_⟩,decode_step hb n⟩
    change hist b (trim (fixed b (digits b n)))=h
    simpa only [encode,natural_step hb,ordinary] using freq

theorem count_integers {b w : ℕ} (hb : 2≤b) {c : Code} (h : admissible b w c) :
    (integerFiber b w (KaprekarImageCodes.value b false w c)).ncard=weight b c := by
  rw [← (positional_bijection hb w _).ncard_eq,count_fiber hb false h]

end KaprekarFiberIntegers
