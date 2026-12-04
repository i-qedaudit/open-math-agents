import SixWordSearch

/-! The generated words are exactly the symmetric paths on the band alphabet with the given frame. -/
namespace SixWordCriteria
open SixBandWords SixStripData SixStripReversal SixWordSearch SixTransferSeeds

structure Fits (s f : ℕ) (v : List ℕ) : Prop where
  length : v.length=s
  valid : letters v
  symmetry : mirror v=v
  path : v.IsChain Edge
  first : ∀ x ∈ v.head?, starts f x=true
  zero : s=0 → zeroOK f=true

theorem retained_half (m : ℕ) : retained (decide (m%2=1)) (m/2)=m := by
  unfold retained
  split <;> simp_all <;> omega

theorem fits_wrap {m f x : ℕ} {v : List ℕ} : Fits (m+2) f (wrap x v) ↔
    x ∈ bands ∧ starts f x=true ∧ v.length=m ∧ middle x v := by
  constructor
  · intro h
    obtain ⟨hx,hv⟩ := (letters_wrap ..).1 h.valid
    have len := h.length
    simp only [wrap,List.length_cons,List.length_append,List.length_nil] at len
    exact ⟨hx,h.first x (by simp [wrap]),by omega,hv,(mirror_wrap hx _).1 h.symmetry,h.path⟩
  · rintro ⟨hx,hs,len,hv,mirrorV,chain⟩
    refine ⟨?_,(letters_wrap ..).2 ⟨hx,hv⟩,(mirror_wrap hx _).2 mirrorV,chain,?_,by omega⟩
    · simp [wrap,len,Nat.add_assoc]
    · intro t ht
      have eq : x=t := by simpa [wrap] using ht
      exact eq ▸ hs

theorem words_spec (s f : ℕ) (v : List ℕ) : v ∈ words s f ↔ Fits s f v := by
  match s with
  | 0 =>
    change (v ∈ if zeroOK f then [[]] else []) ↔ _
    constructor
    · intro mem
      split at mem <;> try simp only [List.not_mem_nil] at mem
      obtain rfl := List.mem_singleton.1 mem
      exact ⟨rfl,by simp [letters],rfl,.nil,by simp,fun _ => by assumption⟩
    · intro h
      obtain rfl := List.length_eq_zero_iff.1 h.length
      simp [h.zero rfl]
  | 1 =>
    change v ∈ (centers.filter (starts f)).map (fun y => [y]) ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨y,h,rfl⟩
      obtain ⟨hy,first⟩ := List.mem_filter.1 h
      obtain ⟨member,mirrorY⟩ := center_mem.1 hy
      refine ⟨rfl,?_,?_,.singleton _,?_,by omega⟩
      · simpa [letters] using member
      · simpa [mirror] using mirrorY
      · intro t ht
        have eq : y=t := by simpa using ht
        exact eq ▸ first
    · intro h
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.1 h.length
      have turn : reflect y=y := by simpa [mirror] using h.symmetry
      exact ⟨y,List.mem_filter.2 ⟨center_mem.2 ⟨h.valid y (by simp),turn⟩,h.first y (by simp)⟩,rfl⟩
  | m+2 =>
    rw [words,branch_mem]
    constructor
    · rintro ⟨x,hx,first,u,hu,rfl⟩
      obtain ⟨len,inside⟩ := (tails_spec ..).1 hu
      rw [retained_half] at len
      exact fits_wrap.2 ⟨hx,first,len,inside⟩
    · intro h
      obtain ⟨x,u,z,rfl⟩ := split_word (v:=v) (by have := h.length; omega)
      obtain rfl := (ends_match h.symmetry).symm
      obtain ⟨hx,first,len,inside⟩ := fits_wrap.1 h
      exact ⟨x,hx,first,u,(tails_spec ..).2 ⟨len.trans (retained_half m).symm,inside⟩,rfl⟩

end SixWordCriteria
