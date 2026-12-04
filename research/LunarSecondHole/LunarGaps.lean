import LunarSupports

/-! An exact local test for the support of a divisor missing its third binary digit. -/
namespace LunarGaps
open LunarSupports Finset

def Adjacent (a : Finset ℕ) (i j : ℕ) := i∈a ∧ j∈a ∧ i<j ∧ ∀ k∈a,i<k → j≤k
def head (a : Finset ℕ) (e t : ℕ) := ∃ j∈a, j≤t ∧ t≤j+e
def body (a : Finset ℕ) (m t : ℕ) := ∃ j∈a, j+3≤t ∧ t≤j+m

theorem hit_iff {a : Finset ℕ} {m e t : ℕ} (he : e ≤ m) :
    t∈sumset a (offsets m e) ↔ head a e t ∨ body a m t := by
  constructor
  · intro h
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_sumset.mp h
    rcases (mem_offsets he).mp hj with s|s
    · exact Or.inl ⟨i,hi,by omega,by omega⟩
    · exact Or.inr ⟨i,hi,by omega,by omega⟩
  · rintro (⟨i,hi,lo,up⟩|⟨i,hi,lo,up⟩)
    · exact mem_sumset.mpr ⟨i,hi,t-i,(mem_offsets he).mpr (Or.inl (by omega)),by omega⟩
    · exact mem_sumset.mpr ⟨i,hi,t-i,(mem_offsets he).mpr (Or.inr ⟨by omega,by omega⟩),by omega⟩

theorem gaps_iff {a : Finset ℕ} {m e p : ℕ} (z : 0∈a) (last : p∈a) (hm : 3 ≤ m) :
    (∀ t, 3≤t → t≤p+m → head a e t ∨ body a m t) ↔
    ∀ i j, Adjacent a i j → ∀ t, i+m<t → t≤j+2 → t≤p+m → head a e t := by
  constructor
  · intro all i j adj t lo hi cap
    rcases all t (by omega) cap with h | ⟨k,hk,klo,khi⟩
    · exact h
    · have gt : i < k := by omega
      have := adj.2.2.2 k hk gt
      omega
  · intro gaps t lo hi
    let lower := a.filter (fun k => k+3≤t)
    have filled : 0∈lower := mem_filter.mpr ⟨z,by omega⟩
    let i := lower.max' ⟨0,filled⟩
    have il := mem_filter.mp (lower.max'_mem ⟨0,filled⟩)
    by_cases near : t ≤ i+m
    · exact Or.inr ⟨i,il.1,il.2,near⟩
    · have ip : i < p := by omega
      let upper := a.filter (fun k => i<k)
      have non : p∈upper := mem_filter.mpr ⟨last,ip⟩
      let j := upper.min' ⟨p,non⟩
      have ju := mem_filter.mp (upper.min'_mem ⟨p,non⟩)
      have adj : Adjacent a i j :=
        ⟨il.1,ju.1,ju.2,fun k hk e => upper.min'_le k (mem_filter.mpr ⟨hk,e⟩)⟩
      have before : t ≤ j+2 := by
        by_contra! h
        have jl : j∈lower := mem_filter.mpr ⟨ju.1,by omega⟩
        have cmp : j ≤ i := lower.le_max' j jl
        have lt := adj.2.2.1
        omega
      exact Or.inl (gaps i j adj t (by omega) before hi)

theorem initial {a : Finset ℕ} (z : 0∈a) :
    head a (headSize a) 0 ∧ head a (headSize a) 1 := by
  constructor
  · exact ⟨0,z,by omega,by omega⟩
  · by_cases one : 1∈a
    · exact ⟨1,one,by omega,by omega⟩
    · exact ⟨0,z,by omega,by simp [headSize,one]⟩

theorem divisor_gaps {a : Finset ℕ} {m p : ℕ} (z : 0∈a) (two : 2∉a)
    (last : p∈a) (bound : ∀ i∈a, i≤p) (hm : 3 ≤ m) :
    divides a (target (p+m) 2) ↔
      ∀ i j, Adjacent a i j → ∀ t, i+m<t → t≤j+2 → head a (headSize a) t := by
  have he : headSize a ≤ m := (head_bound a).trans (by omega)
  rw [maximal_cofactor last bound,second_cofactor z two]
  have incl : sumset a (offsets m (headSize a)) ⊆ target (p+m) 2 := by
    rw [← second_cofactor z two]
    rintro t ht
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_sumset.mp ht
    obtain ⟨cap,ok⟩ := mem_canonical.mp hj
    exact mem_target.mpr ⟨Nat.add_le_add (bound i hi) cap,ok i hi⟩
  constructor
  · intro eq i j adj t lo up
    have h := (gaps_iff (e:=headSize a) z last hm).mp (fun n ge cap =>
      (hit_iff he).mp (eq ▸ mem_target.mpr ⟨cap,by omega⟩))
    have b := bound j adj.2.1
    exact h i j adj t lo up (by omega)
  · intro h
    apply Subset.antisymm incl
    intro t ht
    obtain ⟨cap,ne⟩ := mem_target.mp ht
    apply (hit_iff he).mpr
    rcases (show t=0 ∨ t=1 ∨ 3≤t by omega) with rfl|rfl|ge
    · exact Or.inl (initial z).1
    · exact Or.inl (initial z).2
    · exact (gaps_iff z last hm).mpr (fun i j adj t lo hi _ => h i j adj t lo hi) t ge cap

end LunarGaps
