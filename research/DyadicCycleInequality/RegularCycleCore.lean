import OddFixedConsequences

/-! The outer zero count decreases weakly and a regular periodic orbit evolves by the unit-gap rule. -/
namespace RegularCycleCore
open KaprekarDigits KaprekarWidth LiftCore LiftBags OddFixedFrame OddFixedConsequences

def RegularCycle (B n : ℕ) := (∃ k : ℕ, 0<k ∧ Function.IsPeriodicPt (step (B+1)) k n) ∧
  ∀ i : ℕ, regular B ((step (B+1))^[i] n)

private theorem outer_peel {B : ℤ} (hb : 0 < B) {u p : Word} {z : ℕ} (peel : Peel u p z) (s : ℕ) :
    Peel (frame B s u) (List.replicate s B++p) z := by
  induction s with
  | zero => simpa [frame] using peel
  | succ s ih =>
    have h := Peel.wrap 0 B hb ih
    have shape : frame B (s+1) u = 0::(frame B s u++[B]) := by
      simp only [frame,List.replicate_succ (a:=(0:ℤ)),List.replicate_succ' (a:=B),List.cons_append,List.append_assoc]
    rw [shape,List.replicate_succ,List.cons_append]
    simpa only [sub_zero] using h

private theorem trim_sub (w : Word) : (trim w).Sublist w := by
  simpa only [trim,List.reverse_reverse] using (List.dropWhile_sublist (l:=w.reverse) (· == (0:ℤ))).reverse

theorem forward {B s n : ℕ} (hb : 2≤B) (hs : 0 < s) {x : Bag} (bd : bounded B (asc x))
    (frameEq : hist B n=outer B s x) :
    (hist B (step (B+1) n)).count 0 ≤ s ∧
      (s≤(hist B (step (B+1) n)).count 0 → ready B x ∧ hist B (step (B+1) n)=outer B s (advance B x)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let w := KaprekarNatural.digits (B+1) n
  let u := asc x
  let v := frame B (r+1) u
  have isPerm : w.Perm v := by
    apply Multiset.coe_eq_coe.mp
    change bag w=bag (frame B (r+1) (asc x))
    rw [frame,bag_append,bag_append,bag_replicate,bag_replicate,bag_asc]
    exact frameEq
  have ord := frame_order (B:=(B:ℤ)) (by omega) (r+1) bd (asc_order x)
  have sortedW : sorted w=v :=
    ((List.perm_insertionSort (·≤·) w).trans isPerm).eq_of_pairwise' (List.pairwise_insertionSort ..) ord
  have sortedV : sorted v=v :=
    (List.perm_insertionSort (·≤·) v).eq_of_pairwise' (List.pairwise_insertionSort ..) ord
  have fw : fixed ((B:ℤ)+1) w=fixed ((B:ℤ)+1) v := by
    simp only [fixed,sortedW,sortedV,isPerm.length_eq]
  have own := KaprekarNatural.natural_step (b:=B+1) (by omega) n
  change KaprekarNatural.digits (B+1) (step (B+1) n)=trim (fixed ((B:ℤ)+1) w) at own
  rw [fw] at own
  have next_le : (hist B (step (B+1) n)).count 0 ≤ (fixed ((B:ℤ)+1) v).count 0 := by
    rw [Multiset.coe_count,own]
    exact (trim_sub _).count_le 0
  obtain ⟨p,z,peel⟩ := peel_sorted u (asc_order x)
  have range := NineFixedCore.range_of_peel peel bd
  let t := List.replicate r (B:ℤ)++p
  have statement : Peel v ((B:ℤ)::t) z := by
    simpa only [List.replicate_succ,List.cons_append,v,t] using outer_peel (by omega : 0 < (B:ℤ)) peel (r+1)
  have rv : ∃ a v', ((B:ℤ)::t).reverse=a::v' := List.exists_cons_of_ne_nil (by simp)
  obtain ⟨a,v',reverseEq⟩ := rv
  have allpos {d : ℤ} (hd : d∈(B:ℤ)::t) : 0 < d := by
    rcases List.mem_cons.mp hd with eq|h
    · omega
    · rcases List.mem_append.mp h with h|h
      · have := List.eq_of_mem_replicate h; omega
      · exact (range _ h).1
  have noTail : (0:ℤ)∉v' := by
    intro mem
    have hit : (0:ℤ)∈((B:ℤ)::t).reverse := by rw [reverseEq]; simp [mem]
    exact (lt_irrefl (0:ℤ)) (allpos (List.mem_reverse.mp hit))
  have noGaps : (0:ℤ)∉p.map (fun d => (B:ℤ)-d) := by
    intro mem
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp mem
    have := range d hd
    omega
  have actual := fixed_of_peel (by omega : 2≤(B:ℤ)+1) (frame_valid (by omega : 0<(B:ℤ)) (r+1) bd)
    (List.Perm.refl v) ord statement reverseEq
  have zeros : (fixed ((B:ℤ)+1) v).count 0=r+(if a=1 then 1 else 0) := by
    rw [actual]
    by_cases small : a=1
    · simp [output,t,List.map_append,List.count_replicate,List.count_eq_zero.mpr noTail,
        List.count_eq_zero.mpr noGaps,small,show B≠0 by omega]
    · simp [output,t,List.map_append,List.count_replicate,List.count_eq_zero.mpr noTail,
        List.count_eq_zero.mpr noGaps,small,show a-1≠0 by omega,show B≠0 by omega]
  rw [zeros] at next_le
  refine ⟨by split_ifs at next_le <;> omega,?_⟩
  intro kept
  have least : a=1 := by split_ifs at next_le <;> omega
  have hit : (1:ℤ)∈(B:ℤ)::t := List.mem_reverse.mp (by rw [reverseEq,least]; simp)
  have inner : (1:ℤ)∈p := by
    rcases List.mem_cons.mp hit with e|e
    · omega
    · rcases List.mem_append.mp e with e|e
      · have := List.eq_of_mem_replicate e; omega
      · exact e
  have one : (1:ℤ)∈diffs u := by
    rw [diffs_peel peel]
    exact List.mem_append_left _ (List.mem_append_left _ inner)
  obtain ⟨perm,tail,last⟩ := subtraction (by omega : 0<(B:ℤ)) (s:=r+1) (by omega) bd (asc_order x) one
  have untrim : trim (fixed ((B:ℤ)+1) v)=fixed ((B:ℤ)+1) v := by
    change trim (fixed ((B:ℤ)+1) (frame B (r+1) (asc x)))=_
    rw [last]
    simp [trim,show B≠0 by omega]
  refine ⟨⟨bd,one⟩,?_⟩
  have shape := Multiset.coe_eq_coe.mpr perm
  change bag (fixed ((B:ℤ)+1) v)=bag (frame B (r+1) (reduced B u)) at shape
  change bag (KaprekarNatural.digits (B+1) (step (B+1) n))=_
  rw [own,untrim,shape,frame,bag_append,bag_append,bag_replicate,bag_replicate]
  rfl

theorem extract_core {B n : ℕ} (hb : 2≤B) (reg : regular B n) :
    let s := (hist B n).count 0
    ∃ x : Bag, bounded B (asc x) ∧ hist B n=outer B s x ∧ ∀ j : ℕ, 0<j → j≤B → 0<x.count (j:ℤ) := by
  let h := hist B n
  let s := h.count 0
  let x : Bag := h-s • {0}-s • {(B:ℤ)}
  have cover : s ≤ h.count (B:ℤ) := reg.2.le
  have miss : (B:ℤ)≠0 := by omega
  have zero : x.count 0=0 := by simp [x,s,Multiset.count_sub,Multiset.count_nsmul,Ne.symm miss]
  have top : x.count (B:ℤ)=h.count (B:ℤ)-s := by simp [x,Multiset.count_sub,Multiset.count_nsmul,show B≠0 by omega]
  have inner {j : ℤ} (j0 : j≠0) (jB : j≠B) : x.count j=h.count j := by simp [x,Multiset.count_sub,j0,jB]
  have bounds : bounded B (asc x) := by
    intro j hj
    have pos := Multiset.count_pos.mpr ((Multiset.mem_sort _).mp hj)
    have src : 0 < h.count j := by
      change 0 < x.count j at pos
      simp only [x,Multiset.count_sub] at pos
      omega
    have orig : j∈KaprekarNatural.digits (B+1) n := Multiset.count_pos.mp src
    have lim := KaprekarNatural.valid_digits (b:=B+1) (by omega) n j orig
    by_cases z : j=0
    · subst j; omega
    · omega
  have frame : h=s • {0}+x+s • {(B:ℤ)} := by
    apply Multiset.ext.mpr
    intro j
    by_cases z : j=0
    · subst j; simp [Multiset.count_nsmul,Ne.symm miss,zero,s]
    · by_cases t : j=(B:ℤ)
      · subst j; simp [Multiset.count_nsmul,show B≠0 by omega,top]; omega
      · simp [z,t,inner z t]
  refine ⟨x,bounds,frame,?_⟩
  intro j jp jb
  by_cases eq : j=B
  · subst j
    rw [top]
    exact Nat.sub_pos_of_lt reg.2
  · rw [inner (by omega) (by omega)]
    exact reg.1 _ (by omega) (by omega)

theorem step_zeros {B n : ℕ} (hb : 2≤B) (reg : regular B n) :
    (hist B (step (B+1) n)).count 0≤(hist B n).count 0 := by
  obtain ⟨x,bd,form,_⟩ := extract_core hb reg
  exact (forward hb (reg.1 0 le_rfl (by omega)) bd form).1

theorem zero_constant {B n : ℕ} (hb : 2≤B) (cycle : RegularCycle B n) :
    (hist B n).count 0=(hist B (step (B+1) n)).count 0 := by
  let f := step (B+1)
  obtain ⟨⟨k,pos,ret⟩,all⟩ := cycle
  have down : Antitone (fun j : ℕ => (hist B (f^[j] n)).count 0) := by
    apply antitone_nat_of_succ_le
    intro j
    change (hist B (f^[j+1] n)).count 0≤_
    rw [Function.iterate_succ_apply']
    exact step_zeros hb (all j)
  have back : f^[k] n=n := ret
  have le := down (show 1≤k by omega)
  change (hist B (f^[k] n)).count 0≤(hist B (f n)).count 0 at le
  rw [back] at le
  exact le_antisymm le (step_zeros hb (all 0))

theorem successor_core {B n : ℕ} (hb : 2≤B) (cycle : RegularCycle B n) :
    let s := (hist B n).count 0
    ∃ x : Bag, ready B x ∧ hist B n=outer B s x ∧ hist B (step (B+1) n)=outer B s (advance B x) ∧
      (∀ j : ℕ, 0<j → j≤B → 0<x.count (j:ℤ)) := by
  have reg := cycle.2 0
  obtain ⟨x,bd,form,full⟩ := extract_core hb reg
  have next := (forward hb (reg.1 0 le_rfl (by omega)) bd form).2 (zero_constant hb cycle).le
  exact ⟨x,next.1,form,next.2,full⟩

end RegularCycleCore
