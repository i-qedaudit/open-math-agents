import LiftedRangeCounts
import KaprekarCutPairs
import CumulativeDigitView

/-! Match the combinatorial cuts to the two ranges in the original integer digit condition. -/
namespace KaprekarCoreCuts
open LiftCore LiftBags LiftOrbit OddFixedFrame KaprekarCutPairs

def corePrefix (x : Bag) (i : ℕ) := x.countP (fun d => d≤(i:ℤ))

def digitPairs (C n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range C) ×ˢ (Finset.range C)).filter (fun p => p.1 ≤ p.2 ∧
    (Nat.digits (C+1) n).countP (fun d => decide (d ≤ p.1))=
    (Nat.digits (C+1) n).countP (fun d => decide (p.2 < d)))

theorem mem_digitPairs {C n i j : ℕ} : (i,j)∈digitPairs C n ↔ i≤j ∧ j<C ∧
    (Nat.digits (C+1) n).countP (fun d => decide (d ≤ i))=
    (Nat.digits (C+1) n).countP (fun d => decide (j < d)) := by
  simp only [digitPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

theorem empty_iff (C n : ℕ) : digitPairs C n=∅ ↔ FixedCounter.inequality (C+1) n := by
  constructor
  · intro empty i j sep tied
    have jp : j.val-1+1=j.val := by have := (show i.val < j.val from sep); omega
    have eqp : (fun d : ℕ => decide (j.val-1<d))=(fun d => decide (j.val≤d)) := by
      funext d
      change decide (j.val-1+1 ≤ d)=decide (j.val ≤ d)
      rw [jp]
    have hit : (i.val,j.val-1)∈digitPairs C n := mem_digitPairs.mpr
      ⟨by change i.val<j.val at sep; omega,by omega,by rw [eqp]; exact tied⟩
    simp [empty] at hit
  · intro ok
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,j⟩ h
    obtain ⟨le,jb,e⟩ := mem_digitPairs.mp h
    apply ok ⟨i,by omega⟩ ⟨j+1,by omega⟩ (show i<j+1 by omega)
    exact e

theorem complement (x : Bag) (j : ℕ) :
    corePrefix x j+x.countP (fun d => (j:ℤ)<d)=x.card := by
  have h := congrArg Multiset.card (Multiset.filter_add_not (fun d : ℤ => d≤(j:ℤ)) x)
  simpa only [corePrefix,Multiset.card_add,Multiset.countP_eq_card_filter,not_le] using h

theorem bounds {B : ℕ} {x : Bag} (bd : bounded B (asc x)) (one : 0 < x.count 1) (top : 0 < x.count (B:ℤ)) :
    PrefixBounds B x.card (corePrefix x) := by
  have hasOne := Multiset.count_pos.mp one
  have hasTop := Multiset.count_pos.mp top
  have nonempty : x≠0 := fun e => by simp [e] at hasOne
  refine ⟨Multiset.card_pos.mpr nonempty,?_,?_,?_⟩
  · apply Multiset.countP_eq_zero.mpr
    intro d hd
    have lo := (bd d ((Multiset.mem_sort _).mpr hd)).1
    omega
  · intro a ab
    have high : 0 < x.countP (fun d => (a:ℤ)<d) := Multiset.countP_pos.mpr ⟨_,hasTop,by exact_mod_cast ab⟩
    have sum := complement x a
    omega
  · intro a pos _
    exact Multiset.countP_pos.mpr ⟨1,hasOne,by exact_mod_cast pos⟩

theorem lifted_prefix {B t i : ℕ} (hb : 0<B) {x : Bag} (bd : bounded B (asc x)) (lim : i<t*B) :
    corePrefix (raised B t x) i=repeated B x.card (corePrefix x) i := by
  let q := i/B
  let a := i%B
  have aq : a<B := Nat.mod_lt _ hb
  have qt : q<t := (Nat.div_lt_iff_lt_mul hb).mpr lim
  have cut : ((q:ℤ)*B+(a:ℤ))=(i:ℤ) := by exact_mod_cast expand i B
  have h := LiftedRangeCounts.partial_blocks (by exact_mod_cast hb : 0<(B:ℤ)) bd q (t-q-1)
    (a:=(a:ℤ)) (by positivity) (by exact_mod_cast aq)
  rw [show q+1+(t-q-1)=t by omega,cut] at h
  have inside : (asc x).countP (fun d => decide (d≤(a:ℤ)))=corePrefix x a := by
    change (bag (asc x)).countP (fun d => d≤(a:ℤ))=corePrefix x a
    rw [bag_asc]
    rfl
  rw [inside] at h
  simpa [raised,corePrefix,repeated,q,a,asc,bag] using h

private theorem copies (p : ℤ → Prop) [DecidablePred p] (s : ℕ) (d : ℤ) :
    (s • ({d}:Bag)).countP p=if p d then s else 0 := by
  rw [←bag_replicate,Multiset.coe_countP,List.countP_replicate]
  simp

theorem frame_ranges {C s n i j : ℕ} {x : Bag} (form : hist C n=outer C s x) (lo : i<C) (hi : j<C) :
    (Nat.digits (C+1) n).countP (fun d => decide (d ≤ i))=s+corePrefix x i ∧
    (Nat.digits (C+1) n).countP (fun d => decide (j < d))=s+x.countP (fun d => (j:ℤ)<d) := by
  have low : (hist C n).countP (fun d => d≤(i:ℤ))=s+corePrefix x i := by
    rw [form,outer,Multiset.countP_add,Multiset.countP_add,copies,copies]
    simp [corePrefix,show ¬ ((C:ℤ) ≤ i) by omega]
  have high : (hist C n).countP (fun d => (j:ℤ)<d)=s+x.countP (fun d => (j:ℤ)<d) := by
    rw [form,outer,Multiset.countP_add,Multiset.countP_add,copies,copies]
    simp [hi,Nat.add_comm]
  constructor
  · simpa [hist,KaprekarNatural.digits,List.countP_map,Function.comp_def] using low
  · simpa [hist,KaprekarNatural.digits,List.countP_map,Function.comp_def] using high

theorem frame_pairs {C s n : ℕ} {x : Bag} (form : hist C n=outer C s x) :
    digitPairs C n=pairs C x.card (corePrefix x) := by
  ext ⟨i,j⟩
  rw [mem_digitPairs,mem_pairs]
  constructor
  · rintro ⟨le,hi,e⟩
    obtain ⟨low,high⟩ := frame_ranges form (by omega : i<C) hi
    rw [low,high] at e
    have sum := complement x j
    exact ⟨le,hi,by omega⟩
  · rintro ⟨le,hi,e⟩
    obtain ⟨low,high⟩ := frame_ranges form (by omega : i<C) hi
    have sum := complement x j
    exact ⟨le,hi,by rw [low,high]; omega⟩

theorem lifted_pairs {B t s n : ℕ} {x : Bag} (hb : 0<B) (bd : bounded B (asc x))
    (form : hist (t*B) n=outer (t*B) s (raised B t x)) :
    digitPairs (t*B) n=pairs (t*B) (t*x.card) (repeated B x.card (corePrefix x)) := by
  rw [frame_pairs form,raised_card]
  ext ⟨i,j⟩
  simp only [mem_pairs]
  constructor <;> rintro ⟨le,hi,e⟩ <;> refine ⟨le,hi,?_⟩
  · rwa [lifted_prefix hb bd (by omega : i<t*B),lifted_prefix hb bd hi] at e
  · rwa [lifted_prefix hb bd (by omega : i<t*B),lifted_prefix hb bd hi]

end KaprekarCoreCuts
