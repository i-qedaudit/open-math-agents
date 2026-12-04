import LiftRegular

/-! Fixed digit counts with one zero and two copies of the maximum digit. -/
namespace FixedTransport
open LiftCore LiftBags LiftRuns LiftFamily LiftTail LiftOrbit LiftRegular KaprekarDigits

abbrev interior (B : ℕ) : Bag := bag (lower B)
abbrev full (B : ℕ) : Bag := bag (labels 1 B)
def inside (B : ℕ) (e : Bag) := ∀ d ∈ e, 1 ≤ d ∧ d < B
def crossings (B : ℕ) := (full B).map (fun j => rep B ((B:ℤ)+1-2*j))

theorem interior_sym {B : ℕ} (hb : 0 < B) : symmetric B (interior B) := by
  change (interior B).map (negDigit B)=_
  refine (Multiset.map_congr rfl (fun j hj => rep_neg ((lower_mem hb j).mp hj))).trans ?_
  exact lower_reflect hb

/-- One copy of each label forms a boundary between consecutive digit runs. The remaining
copies contribute the image of their multiset under multiplication by minus two. -/
theorem transition {B : ℕ} (hb : 2 ≤ B) (even : B%2=0) {e : Bag}
    (loc : inside B e) (symm : symmetric B e) :
    ready B (full B+e) ∧ advance B (full B+e)=crossings B+e.map (move B) := by
  let k := fun d : ℤ => e.count d
  let w := fill (fun j => k j+1) (lower B)
  let src := w++[(B:ℤ)]
  have low := (labels_order 1 (B-1)).imp (fun h => ne_of_lt h)
  have counts : bag (fill k (lower B))=e :=
    fill_counts _ low (fun d hd => (lower_mem (by omega) d).mpr (loc d hd))
  have wb : bag w=interior B+e := by
    change bag (fill (fun j => k j+(fun _ => 1) j) (lower B))=_
    rw [fill_sum,counts,fill_const,one_smul,add_comm]
  have bd {d : ℤ} (hd : d ∈ w) : 1 ≤ d ∧ d < B := (lower_mem (by omega) d).mp (fill_mem.mp hd).1
  have wo : w.Pairwise (· ≤ ·) := fill_order _ ((labels_order ..).imp le_of_lt)
  have ord : src.Pairwise (· ≤ ·) := List.pairwise_append.mpr ⟨wo,by simp,fun d hd l hl =>
    (List.mem_singleton.mp hl) ▸ le_of_lt (bd hd).2⟩
  have bounds : bounded B src := by
    intro d hd
    rcases List.mem_append.mp hd with mem|mem
    · have := bd mem; omega
    · have := List.mem_singleton.mp mem; omega
  have split : full B=interior B+{(B:ℤ)} := by rw [full,lower_end (by omega),bag_append]; rfl
  have srcEq : bag src=full B+e := by
    change bag w+{(B:ℤ)}=_
    rw [split,wb]; ac_rfl
  have reflected : (bag w).map (fun j => (B:ℤ)-j)=bag w := calc
    _ = (bag w).map (negDigit B) := Multiset.map_congr rfl (fun j hj => (rep_neg (bd hj)).symm)
    _ = bag w := by rw [wb,Multiset.map_add,show (interior B).map (negDigit B)=_ from interior_sym (by omega),
      show e.map (negDigit B)=_ from symm]
  have dg : diffs src=adjacent (B:ℤ) 0 src := reflected_diffs (reverse_from_sym wo reflected) (by ring)
  let f := fun j : ℤ => (B:ℤ)+1-2*j
  let g := fun j : ℤ => (B:ℤ)-2*j
  have raw : bag (diffs src)=(full B).map f+e.map g := by
    have adj := adjacent_blocks 1 (B:ℤ) k (B-1) [(B:ℤ)]
    rw [show (1:ℤ)+(B-1:ℕ)-1=(B:ℤ)-1 by omega] at adj
    change bag (adjacent (B:ℤ) (1-1) src) =
      (interior B).map f + (bag (fill k (lower B))).map g + {(B:ℤ)-(B-1)-B} at adj
    rw [sub_self,counts,show (B:ℤ)-(B-1)-B=f B by dsimp [f]; ring] at adj
    rw [dg,adj,split,Multiset.map_add,Multiset.map_singleton]
    ac_rfl
  have one : (1:ℤ) ∈ diffs src := by
    change (1:ℤ) ∈ bag (diffs src)
    rw [raw]
    apply Multiset.mem_add.mpr ∘ Or.inl
    exact Multiset.mem_map.mpr ⟨(B/2:ℕ),labels_mem.mpr (by omega),by dsimp [f]; omega⟩
  have ascSrc := ordered_repr ord srcEq
  rw [ready,advance,ascSrc]
  refine ⟨⟨bounds,one⟩,?_⟩
  rw [reduced,bag_map,raw,Multiset.map_add,Multiset.map_map,Multiset.map_map]
  exact congrArg ((full B).map (rep B ∘ f) + ·) (congrArg (fun g' => e.map g') (funext (move_shift B)))

theorem balance {B : ℕ} (hb : 0 < B) :
    crossings B + (interior B).map (move B) = full B + interior B := by
  have fullEq : full B=interior B+{(B:ℤ)} := by rw [full,lower_end hb,bag_append]; rfl
  have top : move B (B:ℤ)=B := by
    change rep B (-2*(B:ℤ))=B
    exact (rep_congr (Int.modEq_iff_dvd.mpr ⟨2,by ring⟩)).trans (rep_zero (by omega))
  have both : crossings B + (full B).map (move B) = 2 • full B := by
    simpa only [crossings,move_shift] using pair_reps hb (B:ℤ)
  apply add_right_cancel (b:={(B:ℤ)})
  calc
    _ = crossings B+(full B).map (move B) := by
      conv_rhs => rw [fullEq,Multiset.map_add,Multiset.map_singleton,top]
      ac_rfl
    _ = 2 • full B := both
    _ = (full B+interior B)+{(B:ℤ)} := by rw [two_nsmul,add_assoc,← fullEq]

/-- Exchange a reflection- and doubling-invariant set of interior labels for c copies of it. -/
theorem trades {B : ℕ} (hb : 2 ≤ B) (even : B%2=0) {s e : Bag} (c : ℕ)
    (neg : symmetric B s) (mult : s.map (move B)=s) (loc : inside B e)
    (trade : e+s=interior B+c • s) : ready B (full B+e) ∧ advance B (full B+e)=full B+e := by
  have mapTrade (f : ℤ → ℤ) (fix : s.map f=s) :
      e.map f + s = (interior B).map f + c • s := by
    simpa only [Multiset.map_add,Multiset.map_nsmul,fix] using congrArg (Multiset.map f) trade
  have symm : symmetric B e := by
    apply add_right_cancel (b:=s)
    have h := mapTrade (negDigit B) neg
    rw [show (interior B).map (negDigit B)=_ from interior_sym (by omega)] at h
    exact h.trans trade.symm
  obtain ⟨safe,next⟩ := transition hb even loc symm
  refine ⟨safe,?_⟩
  rw [next]
  apply add_right_cancel (b:=s)
  rw [add_assoc,mapTrade _ mult,← add_assoc,balance (by omega),add_assoc,← trade,← add_assoc]

theorem realization {B : ℕ} (hb : 0 < B) {e : Bag} (loc : inside B e)
    (safe : ready B (full B+e)) (fix : advance B (full B+e)=full B+e) :
    let n := numeral B (full B+e)
    step (B+1) n=n ∧ primitiveProper (B+1) n ∧ (Nat.digits (B+1) n).length=B+e.card+2 ∧
      bag (KaprekarNatural.digits (B+1) n)={0}+(full B+e)+{(B:ℤ)} := by
  have ns := numeral_step hb safe (by rw [fix]; exact safe)
  rw [fix] at ns
  have word := Multiset.coe_eq_coe.mpr (word_histogram hb safe)
  change bag (LiftOrbit.word B (full B+e))={0}+bag (asc (advance B (full B+e)))+{(B:ℤ)} at word
  rw [fix,bag_asc,← numeral_digits hb safe] at word
  have proper : properCore B (full B+e) := by
    constructor
    · intro j hj hi
      apply Multiset.count_pos.mpr
      exact Multiset.mem_add.mpr (.inl (labels_mem.mpr (by omega)))
    · intro d divides
      have miss : (B:ℤ) ∉ e := fun h => (lt_irrefl (B:ℤ)) (loc _ h).2
      have single : (full B).count (B:ℤ)=1 := by
        rw [Multiset.coe_count]
        exact List.count_eq_one_of_mem ((labels_order 1 B).imp (fun h => ne_of_lt h)) (labels_mem.mpr (by omega))
      have ct := divides B hb (le_refl _)
      rw [Multiset.count_add,single,Multiset.count_eq_zero_of_notMem miss,Nat.add_zero] at ct
      exact Nat.eq_one_of_dvd_one ct
  refine ⟨ns,⟨_,by simpa using safe.1,by simpa using proper,by simpa using word⟩,?_,word⟩
  simpa using numeral_width hb safe

end FixedTransport
