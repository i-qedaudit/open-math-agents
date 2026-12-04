import LiftRegular

/-! An ordinary fixed point with a regular digit histogram has a unit inner gap. -/
namespace NineFixedCore
open KaprekarDigits KaprekarWidth LiftCore LiftBags

theorem range_of_peel {B : ℤ} {u p : Word} {z : ℕ} (peel : Peel u p z) (bd : bounded B u) :
    ∀ d∈p, 1≤d ∧ d<B := by
  induction peel with
  | flat => simp
  | @wrap w inner z a b lt core ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|h
    · have l := bd a (by simp)
      have r := bd b (by simp)
      omega
    · exact ih (fun j hj => bd j (by simp [hj])) d h

private theorem outer {B : ℤ} (hb : 0 < B) {u p : Word} {z : ℕ} (peel : Peel u p z) (s : ℕ) :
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

/-- The digit counts use s outer zero/maximum pairs, leaving x supported on 1 through B. -/
theorem necessary {B s n : ℕ} (hb : 2≤B) (hs : 0 < s) {x : Bag} (bd : bounded B (asc x))
    (hist : bag (KaprekarNatural.digits (B+1) n)=s • {(0:ℤ)}+x+s • {(B:ℤ)})
    (fix : step (B+1) n=n) :
    ready B x ∧ advance B x=x ∧
      KaprekarNatural.digits (B+1) n=fixed ((B:ℤ)+1) (frame B s (asc x)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let w := KaprekarNatural.digits (B+1) n
  let u := asc x
  let v := frame B (r+1) u
  have isPerm : w.Perm v := by
    apply Multiset.coe_eq_coe.mp
    change bag w=bag (frame B (r+1) (asc x))
    rw [frame,bag_append,bag_append,bag_replicate,bag_replicate,bag_asc]
    exact hist
  have ord := frame_order (B:=(B:ℤ)) (by omega) (r+1) bd (asc_order x)
  have sortedW : sorted w=v :=
    ((List.perm_insertionSort (·≤·) w).trans isPerm).eq_of_pairwise' (List.pairwise_insertionSort ..) ord
  have sortedV : sorted v=v :=
    (List.perm_insertionSort (·≤·) v).eq_of_pairwise' (List.pairwise_insertionSort ..) ord
  have fw : fixed ((B:ℤ)+1) w=fixed ((B:ℤ)+1) v := by
    simp only [fixed,sortedW,sortedV,isPerm.length_eq]
  have own := KaprekarNatural.natural_step (b:=B+1) (by omega) n
  rw [fix] at own
  change w=trim (fixed ((B:ℤ)+1) w) at own
  have untrim := (trim_sub (fixed ((B:ℤ)+1) w)).eq_of_length
    (by rw [← own,fixed_length])
  have same : w=fixed ((B:ℤ)+1) v := own.trans (untrim.trans fw)
  have absent : (0:ℤ) ∉ x := by
    intro hz
    have b := bd 0 ((Multiset.mem_sort _).mpr hz)
    omega
  have zeroCount : w.count 0=r+1 := by
    have cnt := congrArg (Multiset.count (0:ℤ)) hist
    simpa [w,Multiset.coe_count,Multiset.count_nsmul,Multiset.count_eq_zero_of_notMem absent,
      Multiset.count_singleton,show (0:ℤ)≠B by omega] using cnt
  obtain ⟨p,z,peel⟩ := peel_sorted u (asc_order x)
  have range := range_of_peel peel bd
  let t := List.replicate r (B:ℤ)++p
  have statement : Peel v ((B:ℤ)::t) z := by
    simpa only [List.replicate_succ,List.cons_append,v,t] using outer (by omega : 0 < (B:ℤ)) peel (r+1)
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
  have least : a=1 := by
    by_contra ne
    rw [same,actual] at zeroCount
    have arith : a-1≠0 := by omega
    simp [output,t,List.map_append,List.count_replicate,List.count_eq_zero.mpr noTail,
      List.count_eq_zero.mpr noGaps,arith,show B≠0 by omega] at zeroCount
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
  have out := Multiset.coe_eq_coe.mpr (subtraction (by omega : 0<(B:ℤ)) (s:=r+1) (by omega) bd (asc_order x) one).1
  change bag (fixed ((B:ℤ)+1) v)=bag (frame B (r+1) (reduced B u)) at out
  rw [← same,frame,bag_append,bag_append,bag_replicate,bag_replicate] at out
  change bag w=_ at hist
  rw [hist] at out
  exact ⟨⟨bd,one⟩,(add_left_cancel (add_right_cancel out)).symm,same⟩

end NineFixedCore
