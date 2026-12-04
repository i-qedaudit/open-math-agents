import LiftTail

/-! Entry from a uniform core into the concentrated stages. -/
namespace LiftEntry
open LiftCore LiftBags LiftRuns LiftFamily LiftTail

def packed (B q : ℕ) : Bag := (q+2) • bag (labels 1 B) + {(B:ℤ)}

def excess (B q : ℕ) : Bag :=
  q • (bag (labels 1 B)).map (fun j => rep B ((B:ℤ)+1-2*j)) + {1} + {(B:ℤ)-1}

theorem packed_eq {B : ℕ} (hb : 0 < B) (q : ℕ) :
    packed B q = uniform B (q+2) (q+2+1) := by
  rw [packed,lower_end hb,bag_append,smul_add,uniform]
  simp only [add_nsmul,one_smul,show bag [(B:ℤ)] = {(B:ℤ)} from rfl]
  ac_rfl

theorem excess_card (B q : ℕ) : (excess B q).card=B*q+2 := by
  simp [excess,Multiset.card_nsmul,Nat.mul_comm]

theorem excess_digits {B : ℕ} (hb : 2 ≤ B) (even : B%2=0) (q : ℕ) {d : ℤ} (hd : d∈excess B q) :
    1 ≤ d ∧ d ≤ B ∧ d%2=1 := by
  have d₂ : (2:ℤ) ∣ B := by exact_mod_cast (Nat.dvd_of_mod_eq_zero even)
  simp only [excess,Multiset.mem_add,Multiset.mem_singleton,Multiset.mem_nsmul,Multiset.mem_map] at hd
  rcases hd with ((⟨_,j,_,rfl⟩|rfl)|rfl)
  · have pos := rep_bound (B:=(B:ℤ)) (by omega) ((B:ℤ)+1-2*j)
    have eq := (rep_mod B ((B:ℤ)+1-2*j)).of_dvd d₂
    change _ % 2 = _ % 2 at eq
    omega
  · omega
  · omega

theorem packed_step {B : ℕ} (hb : 2 ≤ B) (even : B%2=0) (q : ℕ) :
    ready B (packed B q) ∧ advance B (packed B q) = baseCounts B + excess B q := by
  let w := fill (fun _ => q+2) (labels 1 B)
  let src := w++[(B:ℤ)]
  let c := (B:ℤ)+1
  let f (j : ℤ) := c+1-2*j
  let g (j : ℤ) := c-2*j
  have wb : bag w=(q+2) • bag (labels 1 B) := fill_const (q+2) _
  have bd {d : ℤ} (hd : d∈w) : 1 ≤ d ∧ d ≤ B := by
    have := labels_mem.mp (fill_mem.mp hd).1
    omega
  have wo : w.Pairwise (· ≤ ·) := fill_order _ ((labels_order ..).imp le_of_lt)
  have ord : src.Pairwise (· ≤ ·) := List.pairwise_append.mpr ⟨wo,by simp,fun d hd l hl =>
    (List.mem_singleton.mp hl) ▸ (bd hd).2⟩
  have bds : bounded B src := by
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · exact bd h
    · have := List.mem_singleton.mp h; omega
  have srcEq : bag src=packed B q := by change bag w+{(B:ℤ)}=_; rw [wb]; rfl
  have ref : (bag w).map (fun d => c-d)=bag w := by
    rw [wb,Multiset.map_nsmul,all_reflect]
  have dg : diffs src=adjacent c 1 src := reflected_diffs (reverse_from_sym wo ref) (by dsimp [c]; ring)
  have head : ∃ tail, src=1::tail := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B≠0)
    simp [src,w,fill,labels,List.replicate_succ]
  obtain ⟨tail,head⟩ := head
  have corr : bag (adjacent c 1 src)+{(B:ℤ)}=bag (adjacent c 0 src)+{c-2} := by
    rw [head]
    simp only [adjacent,bag_cons,sub_zero]
    rw [show c-1=(B:ℤ) by dsimp [c]; ring,show (B:ℤ)-1=c-2 by dsimp [c]; ring]
    ac_rfl
  have raw : bag (diffs src)+{(B:ℤ)} =
      (bag (labels 1 B)).map f + (q+1) • (bag (labels 1 B)).map g + {c-2*B} + {c-2} := by
    rw [dg,corr]
    have adj := adjacent_blocks 1 c (fun _ => q+1) B [(B:ℤ)]
    change bag (adjacent c (1-1) src) = (bag (labels 1 B)).map f +
      (bag (fill (fun _ => q+1) (labels 1 B))).map g + {c-(1+B-1)-B} at adj
    rw [sub_self,fill_const,Multiset.map_nsmul,show c-(1+B-1)-B=c-2*B by ring] at adj
    rw [adj]
  have one : (1:ℤ) ∈ diffs src := by
    have hit : (1:ℤ) ∈ (bag (labels 1 B)).map g := Multiset.mem_map.mpr
      ⟨(B/2:ℕ),labels_mem.mpr (by omega),by dsimp [g,c]; omega⟩
    have inRaw : (1:ℤ) ∈ bag (diffs src)+{(B:ℤ)} := by
      rw [raw]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
        (.inr (Multiset.mem_nsmul.mpr ⟨by omega,hit⟩))))))
    simpa [show (1:ℤ)≠B by omega] using inRaw
  have source := ordered_repr ord srcEq
  rw [ready,advance,source]
  refine ⟨⟨bds,one⟩,?_⟩
  have oneRep : rep B (c-2*B)=1 := by
    have e : c-2*B ≡ 1 [ZMOD B] := Int.modEq_iff_dvd.mpr ⟨1,by dsimp [c]; ring⟩
    exact (rep_congr e).trans (rep_same (by omega))
  have edgeRep : rep B (c-2)=(B:ℤ)-1 := by
    rw [show c-2=(B:ℤ)-1 by dsimp [c]; ring,rep_same (by omega)]
  have topRep : rep B (B:ℤ)=B := rep_same (by omega)
  have out := congrArg (Multiset.map (rep (B:ℤ))) raw
  simp only [Multiset.map_add,Multiset.map_singleton,Multiset.map_map,Multiset.map_nsmul,
    topRep,oneRep,edgeRep] at out
  change bag (reduced B src)+{(B:ℤ)} = _ at out
  have pad : bag (reduced B src)+{(B:ℤ)} = (baseCounts B+excess B q)+{(B:ℤ)} := calc
    _ = ((bag (labels 1 B)).map (rep B ∘ f)+(bag (labels 1 B)).map (rep B ∘ g)) + excess B q := by
      rw [out,excess,add_nsmul,one_smul]
      dsimp only [Function.comp_apply,Function.comp_def,f,g,c]
      ac_rfl
    _ = 2 • bag (labels 1 B)+excess B q := congrArg (fun s : Bag => s+excess B q) (pair_reps (B:=B) (by omega) c)
    _ = _ := by rw [← base_pad (by omega)]; ac_rfl
  exact add_right_cancel pad

end LiftEntry
