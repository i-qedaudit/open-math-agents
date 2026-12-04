import KaprekarIntervalWeights
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Set.Card

/-! Image histograms of actual integers and fixed-width words. -/
namespace KaprekarImageWords
open KaprekarHistograms KaprekarIntervalWords KaprekarIntervalWeights KaprekarWidth KaprekarNatural KaprekarDigits Set

def observed (b : ℕ) (pad : Bool) (v : List ℤ) : Hist b :=
  hist b (if pad then fixed b v else ordinary b v)

def wordImage (b : ℕ) (pad : Bool) (w : ℕ) : Set (Hist b) :=
  {h | ∃ v : List ℤ, valid b v ∧ v.length=w ∧ observed b pad v=h}

def integerImage (b w : ℕ) : Set (Hist b) :=
  {h | ∃ n : ℕ, (b.digits n).length=w ∧ encode b (step b n)=h}

theorem observed_perm {b : ℕ} (pad : Bool) {u v : List ℤ} (vu : valid b u) (vv : valid b v)
    (p : u.Perm v) : observed b pad u=observed b pad v := by
  have eq := (perm_iff vu vv).mp p
  cases pad
  · exact congrArg (hist b) (same_step vu vv eq)
  · exact congrArg (hist b) (same_fixed vu vv eq)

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

theorem integer_image {b : ℕ} (hb : 2≤b) (w : ℕ) : integerImage b w=wordImage b false w := by
  ext h
  constructor
  · rintro ⟨n,sz,rfl⟩
    exact ⟨digits b n,valid_digits hb n,(List.length_map _).trans sz,
      congrArg (hist b) (natural_step hb n).symm⟩
  · rintro ⟨v,vv,sz,rfl⟩
    have produce {l : List ℤ} (eq : l.length=w) (num : ∃ n, digits b n=l)
        (stepEq : observed b false l=observed b false v) :
        observed b false v∈integerImage b w := by
      obtain ⟨n,hn⟩ := num
      refine ⟨n,?_,?_⟩
      · have e := congrArg List.length hn; simpa [digits,eq] using e
      · simpa only [encode,natural_step hb,hn,observed,Bool.false_eq_true,↓reduceIte] using stepEq
    by_cases nz : ∃ a ∈ v, a≠0
    · obtain ⟨a,ha,ne⟩ := nz
      obtain ⟨l,r,rfl⟩ := List.append_of_mem ha
      let s := (l++r)++[a]
      have p : (l++a::r).Perm s := by
        simpa only [s,List.append_assoc,List.append_nil] using (List.perm_middle (l₁:=r) (l₂:=[]) (a:=a)).symm.append_left l
      have vs : valid b s := fun d hd => vv d (p.mem_iff.mpr hd)
      exact produce (p.length_eq.symm.trans sz) (numeral hb s vs (by simp [s,ne]))
        (observed_perm false vs vv p.symm)
    · have constant : v=List.replicate w 0 := by
        rw [← sz]; apply List.eq_replicate_length.mpr; simpa using nz
      let s := List.replicate w (1:ℤ)
      have vs : valid b s := fun d hd => by have := List.eq_of_mem_replicate hd; omega
      have same (d : ℤ) : observed b false (List.replicate w d)=0 := by
        simp [observed,ordinary,flat_fixed (by exact_mod_cast hb : 2≤(b:ℤ)),trim]
      exact produce (by simp [s]) (numeral hb s vs (by simp [s]))
        ((same 1).trans (constant ▸ (same 0)).symm)

theorem length_word {b : ℕ} (m : Fin b) (z : ℕ) (es : List (Edge b)) :
    (word m z es).length=2*es.length+z := by
  induction es with
  | nil => simp [word]
  | cons e es ih => simp [word,ih]; omega

theorem word_image_iff {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) (h : Hist b) :
    h∈wordImage b pad w ↔ ∃ (m : Fin b) (z : ℕ) (es : List (Edge b)),
      good m es ∧ 2*es.length+z=w ∧ observed b pad (word m z es)=h := by
  constructor
  · rintro ⟨v,vv,sz,rfl⟩
    let s := sorted v
    have perm : s.Perm v := List.perm_insertionSort _ _
    have ord : s.Pairwise (·≤·) := List.pairwise_insertionSort _ _
    have vs : valid b s := fun d hd => vv d (perm.mem_iff.mp hd)
    obtain ⟨p,z,peel⟩ := peel_sorted s ord
    obtain ⟨m,es,ok,sw,_⟩ := extract hb peel ord vs
    exact ⟨m,z,es,ok,(length_word m z es).symm.trans (sw ▸ perm.length_eq.trans sz),
      sw ▸ observed_perm pad vs vv perm⟩
  · rintro ⟨m,z,es,ok,sz,rfl⟩
    exact ⟨_,valid_word m z es,(length_word _ _ _).trans sz,rfl⟩

end KaprekarImageWords
