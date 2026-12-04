import DyadicCyclePatterns
import PositiveCoreCuts

/-! Cumulative counts and primitivity tests for symmetric sparse states. -/
namespace DyadicStateCuts
open LiftCore LiftBags LiftFamily LiftTail LiftRegular DyadicSparseCore KaprekarCutPairs KaprekarCoreCuts

def ties (B : ℕ) (x : Bag) := pairs B x.card (corePrefix x)

theorem bounded_state {B : ℕ} (hb : 0<B) (q : ℤ) (xs : Weights) : bounded B (asc (state B q xs)) := by
  intro d hd
  have mem := (Multiset.mem_sort _).mp hd
  rcases Multiset.mem_add.mp mem with base|extra
  · have pos := Multiset.count_pos.mpr base
    rw [basal hb] at pos
    split_ifs at pos <;> omega
  · exact supported hb q xs d extra

theorem interior {B : ℕ} (hb : 0<B) (q : ℤ) (xs : Weights) {j : ℕ} (lo : 0<j) (hi : j<B) :
    2≤(state B q xs).count (j:ℤ) := by
  rw [state,Multiset.count_add,basal hb,if_pos ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩]
  omega

theorem full {B : ℕ} (hb : 0<B) (q : ℤ) (xs : Weights) (j : ℕ) (lo : 0<j) (hi : j≤B) :
    0<(state B q xs).count (j:ℤ) := by
  by_cases same : j=B
  · subst j
    rw [state,Multiset.count_add,base_top hb]
    omega
  · have h := interior hb q xs lo (lt_of_le_of_ne hi same)
    omega

theorem proper_two {B : ℕ} (hb : 0<B) {q : ℤ} {xs : Weights} {j : ℕ} (lo : 0<j) (hi : j≤B)
    (two : (state B q xs).count (j:ℤ)=2) (odd : Odd ((state B q xs).count (B:ℤ))) :
    properCore B (state B q xs) := by
  refine ⟨full hb q xs,?_⟩
  intro d divs
  have h := Nat.dvd_gcd (divs j lo hi) (divs B hb le_rfl)
  rw [two,(Nat.coprime_two_left.mpr odd : Nat.gcd 2 _=1)] at h
  exact Nat.eq_one_of_dvd_one h

theorem tail_clean {B : ℕ} (hb : 0<B) (q : ℤ) (xs : Weights) (miss : (B:ℤ)∉atoms B q xs) :
    ties B (state B q xs)=∅ := by
  apply PositiveCoreCuts.symmetric_clean hb (bounded_state hb q xs) (state_sym hb q xs)
  · rw [state,Multiset.count_add,base_top hb,Multiset.count_eq_zero_of_notMem miss,Nat.add_zero]
  · exact fun _ l h => interior hb q xs l h

theorem atoms_card (B : ℕ) (q : ℤ) (xs : Weights) : (atoms B q xs).card=2*(xs.map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [atoms,pair,Multiset.card_add,Multiset.card_nsmul,Multiset.card_singleton,ih,List.map_cons,List.sum_cons]
    ring

theorem mass {B : ℕ} (hb : 0<B) (q : ℤ) {xs : Weights} (weights : (xs.map Prod.snd).sum=15) :
    (state B q xs).card=2*B+29 := by
  rw [state,Multiset.card_add,baseCounts,uniform_card,atoms_card,weights]
  omega

theorem copies_prefix (i c : ℕ) (x : Bag) :
    (c • x).countP (fun d => d≤(i:ℤ))=c*x.countP (fun d => d≤(i:ℤ)) := by
  induction c with
  | zero => simp
  | succ c ih => rw [succ_nsmul,Multiset.countP_add,ih,Nat.succ_mul]

theorem low_base {B i : ℕ} (lim : i<B) : corePrefix (baseCounts B) i=2*i := by
  have decomp : lower B=labels 1 i++labels (1+(i:ℤ)) (B-1-i) := by
    rw [lower,←labels_join,show i+(B-1-i)=B-1 by omega]
  have l : (bag (labels 1 i)).countP (fun d => d≤(i:ℤ))=i := by
    rw [Multiset.coe_countP]
    apply Eq.trans _ (labels_length 1 i)
    apply List.countP_eq_length.mpr
    intro d hd
    have h := labels_mem.mp hd
    simp only [decide_eq_true_eq]
    omega
  have h : (bag (labels (1+(i:ℤ)) (B-1-i))).countP (fun d => d≤(i:ℤ))=0 := by
    apply Multiset.countP_eq_zero.mpr
    intro d hd
    have bd := labels_mem.mp hd
    omega
  have t : ({(B:ℤ)}:Bag).countP (fun d => d≤(i:ℤ))=0 := by
    apply Multiset.countP_eq_zero.mpr
    intro d hd
    obtain rfl := Multiset.mem_singleton.mp hd
    omega
  simp only [corePrefix,baseCounts,uniform,decomp,bag_append,Multiset.countP_add,copies_prefix,l,h,t]
  omega

theorem low_state {B i : ℕ} (lim : i<B) (q : ℤ) (xs : Weights) :
    corePrefix (state B q xs) i=2*i+(atoms B q xs).countP (fun d => d≤(i:ℤ)) :=
  (Multiset.countP_add ..).trans (congrArg (·+_) (low_base lim))

theorem singleton_prefix (z : ℤ) (i : ℕ) :
    ({z}:Bag).countP (fun d => d≤(i:ℤ)) = if z≤(i:ℤ) then 1 else 0 := by
  change ([z]:List ℤ).countP _=_
  simp

end DyadicStateCuts
