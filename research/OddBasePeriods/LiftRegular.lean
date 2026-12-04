import LiftCycle
import LiftOrbit

/-! Primitive proper regularity for every member of the constructed integer cycles. -/
namespace LiftRegular
open LiftLayers LiftCore LiftBags LiftFamily LiftTail LiftEntry LiftDyadic LiftCycle LiftOrbit KaprekarDigits

/-- All reduced counts are positive and their only common positive divisor is one. -/
def properCore (B : ℕ) (x : Bag) :=
  (∀ j : ℕ, 0 < j → j≤B → 0 < x.count (j:ℤ)) ∧
  ∀ d : ℕ, (∀ j : ℕ, 0 < j → j≤B → d ∣ x.count (j:ℤ)) → d=1

/-- Removing one zero and one maximum digit leaves a proper core on labels 1 through b-1. -/
def primitiveProper (b n : ℕ) := ∃ x : Bag, bounded (b-1:ℕ) (asc x) ∧ properCore (b-1) x ∧
  bag (KaprekarNatural.digits b n) = {0}+x+{((b-1:ℕ):ℤ)}

private theorem lower_count {B j : ℕ} (hj : 0 < j) (hi : j<B) :
    (bag (lower B)).count (j:ℤ) = 1 := by
  rw [Multiset.coe_count]
  exact List.count_eq_one_of_mem ((labels_order 1 (B-1)).imp (fun h => ne_of_lt h))
    ((lower_mem (B:=B) (by omega) _).mpr (by omega))

theorem stage_proper {B h i : ℕ} (hb : 2≤B) (le : i≤h) : properCore B (stage B h i) := by
  have q := power_ge h
  have a := power_ge i
  constructor
  · intro j hj ji
    by_cases eq : j=B
    · subst j
      have := stage_top hb h i le
      omega
    · have jc := lower_count hj (by omega : j<B)
      simp [stage,uniform,Multiset.count_nsmul,jc,eq]
      omega
  · intro d divs
    have da := divs 1 (by decide) (by omega)
    rw [Nat.cast_one,stage_one hb] at da
    have dc := divs B (by omega) (le_refl _)
    rw [stage,uniform_top (by omega)] at dc
    have bound := Nat.mul_le_mul (Nat.sub_le B 1) (power_mono le)
    have tot := dvd_add (dvd_mul_of_dvd_right da (B-1)) dc
    rw [show (B-1)*power i+(B*power h+1-(B-1)*power i)=B*power h+1 by omega] at tot
    have ev : Even (B*power h) := (Nat.even_iff.mpr (power_even h)).mul_left B
    obtain ⟨z,hz⟩ := ev
    have cop : Nat.Coprime 2 (B*power h+1) := Nat.coprime_two_left.mpr ⟨z,by omega⟩
    have dg := Nat.dvd_gcd da tot
    rw [show (power i).gcd (B*power h+1)=1 from cop.pow_left (i+1)] at dg
    exact Nat.eq_one_of_dvd_one dg

theorem tail_proper (v h j : ℕ) (le : j≤v) : properCore (power v) (tailState v h j) := by
  let B := power v
  let e := pushed B (excess B (power h-2)) j
  have hb : 2≤B := power_ge v
  have miss : (B:ℤ) ∉ e := fun hd => (lt_irrefl (B:ℤ)) (before v (power h-2) j le hd).2
  have mc : (baseCounts B+e).count (B:ℤ)=1 := by
    rw [Multiset.count_add,base_top (by omega),Multiset.count_eq_zero_of_notMem miss,Nat.add_zero]
  change properCore B (baseCounts B+e)
  constructor
  · intro a ha ab
    by_cases eq : a=B
    · subst a; omega
    · have lc := lower_count ha (by omega : a<B)
      simp [baseCounts,uniform,Multiset.count_nsmul,lc]
  · intro d divs
    have z := divs B (by omega) (le_refl _)
    rw [mc] at z
    exact Nat.eq_one_of_dvd_one z

theorem cycle_proper (v h j : ℕ) :
    properCore (power v) ((advance (power v))^[j] (stage (power v) h 0)) := by
  obtain ⟨_,ret,_⟩ := cycle v h
  rw [← ret.iterate_mod_apply j]
  let r := j%(h+v+2)
  have lt : r<h+v+2 := Nat.mod_lt _ (by omega)
  change properCore _ (_^[r] _)
  by_cases le : r≤h
  · rw [stage_iter (power_ge v) le]
    exact stage_proper (power_ge v) le
  · let i := r-(h+1)
    have eq : r=h+1+i := by dsimp [i]; omega
    have iv : i≤v := by omega
    rw [eq,tail_iter v h i (by omega)]
    exact tail_proper v h i iv

theorem raised_proper {B : ℕ} (hb : 0 < B) {x : Bag} (bd : bounded B (asc x)) (proper : properCore B x)
    (t : ℕ) : properCore ((t+1)*B) (raised B (t+1) x) := by
  constructor
  · intro j hj hi
    let m := (j-1)/B
    let r := (j-1)%B+1
    have mb : m<t+1 := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
    have rem := Nat.mod_lt (j-1) hb
    have rb : 1≤r ∧ r≤B := by dsimp [r]; omega
    have places := Nat.mod_add_div (j-1) B
    have eq : m*B+r=j := by dsimp [m,r]; rw [Nat.mul_comm]; omega
    have has : (r:ℤ) ∈ asc x := (Multiset.mem_sort _).mpr (Multiset.count_pos.mp (proper.1 r rb.1 rb.2))
    apply Multiset.count_pos.mpr
    apply List.mem_flatMap.mpr
    refine ⟨⟨m,mb⟩,List.mem_finRange _,List.mem_map.mpr ⟨(r:ℤ),has,?_⟩⟩
    exact_mod_cast eq
  · intro d divides
    apply proper.2 d
    intro j hj ji
    have le : j≤(t+1)*B := by nlinarith
    have lifted := divides j hj le
    have kept := congrArg (List.count (j:ℤ)) (first_block (by exact_mod_cast hb) t bd)
    rw [List.count_filter (by exact decide_eq_true (by exact_mod_cast ji : (j:ℤ)≤B))] at kept
    change (layers (B:ℤ) (t+1) (asc x)).count (j:ℤ)=(asc x).count (j:ℤ) at kept
    change d ∣ (bag (layers (B:ℤ) (t+1) (asc x))).count (j:ℤ) at lifted
    rw [Multiset.coe_count,kept,← Multiset.coe_count] at lifted
    change d ∣ (bag (asc x)).count (j:ℤ) at lifted
    simpa only [bag_asc] using lifted

theorem numeral_proper {B : ℕ} (hb : 0 < B) {x : Bag}
    (safe : ∀ i, ready B ((advance B)^[i] x)) (all : ∀ i, properCore B ((advance B)^[i] x)) (j : ℕ) :
    primitiveProper (B+1) ((step (B+1))^[j] (numeral B x)) := by
  rw [numeral_iterate hb safe]
  let y := (advance B)^[j] x
  have sy : ready B y := safe j
  have safeNext : ready B (advance B y) := by simpa only [Function.iterate_succ_apply'] using safe (j+1)
  have isProper : properCore B (advance B y) := by simpa only [Function.iterate_succ_apply'] using all (j+1)
  refine ⟨advance B y,safeNext.1,isProper,?_⟩
  rw [numeral_digits hb sy]
  have eq := Multiset.coe_eq_coe.mpr (word_histogram hb sy)
  change bag (word B y) = {0}+bag (asc (advance B y))+{(B:ℤ)} at eq
  simpa using eq

end LiftRegular
