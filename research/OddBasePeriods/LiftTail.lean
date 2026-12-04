import LiftFamily

/-! The excess above (2,...,2,1) moves by -2 modulo the maximum digit. -/
namespace LiftTail
open LiftCore LiftBags LiftRuns LiftFamily

theorem base_pad {B : ℕ} (hb : 0 < B) :
    baseCounts B + {(B:ℤ)} = 2 • bag (labels 1 B) := by
  rw [lower_end hb,bag_append,smul_add]
  change 2 • bag (lower B) + (1:ℕ) • {(B:ℤ)} + {(B:ℤ)} = 2 • bag (lower B) + 2 • {(B:ℤ)}
  simp [two_nsmul, add_assoc]

theorem base_top {B : ℕ} (hb : 0 < B) : (baseCounts B).count (B:ℤ)=1 := uniform_top hb _ _

theorem move_shift (B : ℕ) (j : ℤ) : rep B ((B:ℤ)-2*j)=move B j := by
  apply rep_congr
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-1,by ring⟩

theorem tail_rule {B : ℕ} (hb : 2 ≤ B) (even : B%2=0) {e : Bag}
    (loc : ∀ d ∈ e, 1 ≤ d ∧ d < B) (symm : symmetric B (baseCounts B+e)) :
    ready B (baseCounts B+e) ∧ advance B (baseCounts B+e)=baseCounts B+e.map (move B) := by
  let k (j : ℤ) := 1+e.count j
  let w := fill (fun j => k j+1) (lower B)
  let src := w++[(B:ℤ)]
  have loN := (labels_order 1 (B-1)).imp (fun h => ne_of_lt h)
  have counted : bag (fill (fun j => e.count j) (lower B))=e :=
    fill_counts _ loN (fun d hd => (lower_mem (by omega) d).mpr (loc d hd))
  have wk : bag (fill k (lower B))=bag (lower B)+e := by
    rw [show k=(fun j => (fun _ => 1) j + (fun d => e.count d) j) from rfl,fill_sum,fill_const,counted,one_smul]
  have wb : bag w=2 • bag (lower B)+e := by
    rw [show w=fill (fun j => k j+(fun _ => 1) j) (lower B) from rfl,fill_sum,fill_const,wk,one_smul,two_nsmul]
    ac_rfl
  have bd {d : ℤ} (hd : d∈w) : 1 ≤ d ∧ d < B := (lower_mem (by omega) d).mp (fill_mem.mp hd).1
  have wo : w.Pairwise (· ≤ ·) := fill_order _ ((labels_order ..).imp le_of_lt)
  have ord : src.Pairwise (· ≤ ·) := List.pairwise_append.mpr ⟨wo,by simp,fun d hd l hl =>
    (List.mem_singleton.mp hl) ▸ le_of_lt (bd hd).2⟩
  have bds : bounded B src := by
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · have := bd h; omega
    · have := List.mem_singleton.mp h; omega
  have srcEq : bag src=baseCounts B+e := by
    change bag w+{(B:ℤ)}=2 • bag (lower B)+(1:ℕ) • {(B:ℤ)}+e
    rw [wb,one_smul]
    ac_rfl
  have neg : (bag w).map (negDigit B)=bag w := by
    rw [symmetric,← srcEq] at symm
    change ((bag w)+{(B:ℤ)}).map (negDigit B)=bag w+{(B:ℤ)} at symm
    simpa [Multiset.map_add,neg_top (by omega : 0 < B)] using symm
  have rev := reverse_from_sym wo (c:=(B:ℤ)) (calc
    (bag w).map (fun j => (B:ℤ)-j) = (bag w).map (negDigit B) :=
      Multiset.map_congr rfl (fun j hj => (rep_neg (bd hj)).symm)
    _ = _ := neg)
  have dg : diffs src=adjacent (B:ℤ) 0 src := reflected_diffs rev (by ring)
  let f (j : ℤ) := (B:ℤ)+1-2*j
  let g (j : ℤ) := (B:ℤ)-2*j
  have raw : bag (diffs src) = (bag (labels 1 B)).map f + (bag (lower B)+e).map g := by
    have adj := adjacent_blocks 1 (B:ℤ) k (B-1) [(B:ℤ)]
    rw [show (1:ℤ)+(B-1:ℕ)-1=(B:ℤ)-1 by omega] at adj
    change bag (adjacent (B:ℤ) (1-1) src) = (bag (lower B)).map f + (bag (fill k (lower B))).map g +
      {(B:ℤ)-(B-1)-B} at adj
    rw [sub_self,wk,show (B:ℤ)-(B-1)-B=f B by dsimp [f]; ring] at adj
    rw [dg,adj,lower_end (by omega),bag_append]
    simp only [Multiset.map_add,show bag [(B:ℤ)] = {(B:ℤ)} from rfl,Multiset.map_singleton]
    dsimp only [f,g]
    ac_rfl
  have one : (1:ℤ) ∈ diffs src := by
    change (1:ℤ) ∈ bag (diffs src)
    rw [raw]
    apply Multiset.mem_add.mpr ∘ Or.inl
    apply Multiset.mem_map.mpr
    refine ⟨(B/2:ℕ),?_,?_⟩
    · exact labels_mem.mpr (by omega)
    · dsimp [f]; omega
  have source := ordered_repr ord srcEq
  rw [ready,advance,source]
  refine ⟨⟨bds,one⟩,?_⟩
  have edgeTop : (rep (B:ℤ) ∘ g) B = B := by
    change rep B ((B:ℤ)-2*B)=B
    rw [show (B:ℤ)-2*B= -(B:ℤ) by ring]
    exact neg_top (by omega)
  have finish : (bag (lower B)).map (rep B ∘ g) + {(B:ℤ)} = (bag (labels 1 B)).map (rep B ∘ g) := by
    rw [lower_end (by omega),bag_append,Multiset.map_add]
    change _ = _ + {(rep (B:ℤ) ∘ g) B}
    rw [edgeTop]
  have shift : (rep (B:ℤ) ∘ g) = move B := funext (move_shift B)
  have sum : bag (reduced B src)+{(B:ℤ)}=(baseCounts B+e.map (move B))+{(B:ℤ)} := calc
    _ = ((bag (labels 1 B)).map (rep B ∘ f) + ((bag (lower B)).map (rep B ∘ g) + {(B:ℤ)})) +
        e.map (rep B ∘ g) := by
      rw [reduced,bag_map,raw]
      simp only [Multiset.map_add,Multiset.map_map]
      ac_rfl
    _ = 2 • bag (labels 1 B) + e.map (move B) := by
      rw [finish]
      change ( (bag (labels 1 B)).map (fun j => rep B ((B:ℤ)+1-2*j)) +
        (bag (labels 1 B)).map (fun j => rep B ((B:ℤ)-2*j))) + _ = _
      rw [pair_reps (by omega),shift]
    _ = _ := by rw [← base_pad (by omega)]; ac_rfl
  exact add_right_cancel sum

end LiftTail
