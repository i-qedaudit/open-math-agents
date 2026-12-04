import LiftRuns

/-! The uniform and concentrated stages of the power-of-two construction. -/
namespace LiftFamily
open LiftCore LiftBags LiftRuns KaprekarDigits

def lower (B : ℕ) := labels 1 (B-1)
def uniform (B a c : ℕ) : Bag := a • bag (lower B) + c • {(B:ℤ)}
def baseCounts (B : ℕ) := uniform B 2 1
def negDigit (B : ℕ) (d : ℤ) := rep B (-d)
def move (B : ℕ) (d : ℤ) := rep B (-2*d)
def symmetric (B : ℕ) (x : Bag) := x.map (negDigit B)=x

theorem lower_mem {B : ℕ} (hb : 0 < B) (d : ℤ) : d ∈ lower B ↔ 1 ≤ d ∧ d < B := by
  unfold lower
  rw [labels_mem]
  omega

theorem lower_end {B : ℕ} (hb : 0 < B) : labels 1 B = lower B ++ [(B:ℤ)] := by
  have e := labels_end 1 (B-1)
  rw [show B-1+1=B by omega,show (1:ℤ)+(B-1:ℕ)=B by omega] at e
  exact e

theorem lower_reflect {B : ℕ} (hb : 0 < B) : (bag (lower B)).map (fun j => (B:ℤ)-j)=bag (lower B) := by
  have e := reflect_labels 1 B (B-1)
  rw [show (B:ℤ)-1-(B-1:ℕ)+1=1 by omega] at e
  have p := congrArg bag e
  simpa only [bag_map, Multiset.coe_reverse, lower] using p

theorem all_reflect (B : ℕ) : (bag (labels 1 B)).map (fun j => (B:ℤ)+1-j)=bag (labels 1 B) := by
  have e := reflect_labels 1 ((B:ℤ)+1) B
  rw [show (B:ℤ)+1-1-B+1=1 by ring] at e
  simpa only [bag_map, Multiset.coe_reverse] using congrArg bag e

theorem neg_top {B : ℕ} (hb : 0 < B) : negDigit B B=B := by
  change rep B (-(B:ℤ))=B
  rw [rep_congr (show -(B:ℤ) ≡ 0 [ZMOD B] from Int.modEq_iff_dvd.mpr ⟨1, by ring⟩),rep_zero (by omega)]

theorem advance_sym (B : ℕ) (x : Bag) : symmetric B (advance B x) := by
  let u := asc x
  have rev : (diffs u).reverse=(diffs u).map (fun d => -d) := by
    unfold diffs
    rw [List.reverse_zipWith (by simp), List.reverse_reverse,List.map_zipWith,List.zipWith_comm (as:=u)]
    simp
  change (bag ((diffs u).map (rep B))).map (negDigit B) = bag ((diffs u).map (rep B))
  rw [bag_map,Multiset.map_map]
  have f : (negDigit B ∘ rep B) = (rep B ∘ fun d => -d) := by
    funext d
    exact rep_congr (rep_mod B d).neg
  rw [f,← Multiset.map_map,← bag_map,← rev]
  simp

theorem uniform_card (B a c : ℕ) : (uniform B a c).card=(B-1)*a+c := by
  simp [uniform,Multiset.card_nsmul,lower,Nat.mul_comm]

theorem uniform_top {B : ℕ} (hb : 0 < B) (a c : ℕ) : (uniform B a c).count (B:ℤ) = c := by
  have miss : (B:ℤ) ∉ lower B := by simp [lower_mem hb]
  simp [uniform,Multiset.count_nsmul,Multiset.count_add,Multiset.coe_count, List.count_eq_zero.mpr miss]

private theorem peel_max (B : ℤ) (w : Word) (z : ℕ) (bd : ∀ d∈w, d<B) :
    Peel (w++List.replicate (z+w.length) B) (w.map (fun d => B-d)) z := by
  induction w with
  | nil => simpa using Peel.flat B z
  | cons a w ih =>
    have p := Peel.wrap a B (bd a (by simp)) (ih (fun d hd => bd d (by simp [hd])))
    simpa only [List.cons_append,List.map_cons,List.length_cons,Nat.add_succ,List.replicate_succ' (a:=B),
      List.append_assoc] using p

theorem dominant {B a : ℕ} (hb : 2 ≤ B) (ha : 0 < a) (z : ℕ) :
    let x := uniform B a ((B-1)*a+z)
    ready B x ∧ advance B x = uniform B (2*a) z := by
  let w := fill (fun _ => a) (lower B)
  let src := w ++ List.replicate (z+w.length) (B:ℤ)
  have wb : bag w=a • bag (lower B) := fill_const a _
  have len : w.length=(B-1)*a := by
    have eq := congrArg Multiset.card wb
    simpa [lower,Multiset.card_nsmul,Nat.mul_comm] using eq
  have bd {d : ℤ} (hd : d∈w) : 1 ≤ d ∧ d < B := (lower_mem (by omega) d).mp (fill_mem.mp hd).1
  have v : bounded B src := by
    intro d hd
    rcases List.mem_append.mp hd with mem|mem
    · have := bd mem; omega
    · have := List.eq_of_mem_replicate mem; omega
  have ord : src.Pairwise (· ≤ ·) := by
    apply List.pairwise_append.mpr
    exact ⟨fill_order _ ((labels_order ..).imp le_of_lt), List.pairwise_replicate_of_refl,
      fun d hd e he => (List.eq_of_mem_replicate he) ▸ le_of_lt (bd hd).2⟩
  have eq : bag src = uniform B a ((B-1)*a+z) := by
    simp only [src,bag_append,bag_replicate,uniform,wb,len,Nat.add_comm z]
  have hp := peel_max (B:ℤ) w z (fun d hd => (bd hd).2)
  have one : (1:ℤ) ∈ diffs src := by
    rw [show src=_ from rfl,diffs_peel hp]
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨(B:ℤ)-1,fill_mem.mpr ⟨(lower_mem (by omega) _).mpr (by omega),ha⟩,by omega⟩
  have pmap : (bag w).map (fun d => (B:ℤ)-d) = bag w := by
    rw [wb,Multiset.map_nsmul,lower_reflect (by omega)]
  have source := ordered_repr ord eq
  dsimp only
  rw [ready,advance,source]
  refine ⟨⟨v,one⟩,?_⟩
  rw [show src=_ from rfl,reduced_peel (by omega) hp v]
  simp only [bag_append,bag_map,Multiset.coe_reverse,bag_replicate,pmap,uniform,two_mul,add_nsmul,← wb]
  ac_rfl

end LiftFamily
