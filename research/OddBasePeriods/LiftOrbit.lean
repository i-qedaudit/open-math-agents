import LiftLayers
import LiftBags

/-! Realize periodic reduced histograms and preserve their least periods after a change of base. -/
namespace LiftOrbit
open LiftCore LiftBags LiftLayers KaprekarWidth KaprekarDigits

def raised (B : ℤ) (t : ℕ) (x : Bag) := bag (layers B t (asc x))

theorem asc_raised {B : ℤ} (hb : 0 < B) {x : Bag} (h : bounded B (asc x)) (t : ℕ) :
    asc (raised B t x) = layers B t (asc x) :=
  asc_from (layers_order hb h (asc_order x))

theorem raised_ready {B : ℤ} (hb : 0 < B) {x : Bag} (hx : ready B x) (h : ℕ) :
    ready ((2*h+1:ℕ)*B) (raised B (2*h+1) x) := by
  rw [ready,asc_raised hb hx.1]
  exact ⟨layers_bound hb hx.1,layers_one B h hx.2⟩

theorem raised_next {B : ℤ} (hb : 0 < B) {x : Bag} (hx : ready B x) (h : ℕ) :
    advance ((2*h+1:ℕ)*B) (raised B (2*h+1) x) = raised B (2*h+1) (advance B x) := by
  rw [advance,asc_raised hb hx.1,raised]
  apply Multiset.coe_eq_coe.mpr
  apply (reduced_layers hb h (asc x)).trans
  apply layers_perm
  exact Multiset.coe_eq_coe.mp (bag_asc (advance B x)).symm

theorem first_block {B : ℤ} (hb : 0 < B) (n : ℕ) {u : Word} (hu : bounded B u) :
    (layers B (n+1) u).filter (fun d => decide (d≤B)) = u := by
  rw [layers,List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.filter_append,List.filter_flatMap]
  have first : u.filter (fun d => decide (d≤B))=u := List.filter_eq_self.mpr
    (fun d hd => decide_eq_true (hu d hd).2)
  simp [first]
  intro j a ha
  have va := hu a ha
  have z : 0 ≤ (j.val:ℤ)*B := by positivity
  nlinarith

theorem raised_inj {B : ℤ} (hb : 0 < B) {x y : Bag}
    (hx : bounded B (asc x)) (hy : bounded B (asc y)) (n : ℕ)
    (e : raised B (n+1) x = raised B (n+1) y) : x=y := by
  have words := congrArg asc e
  rw [asc_raised hb hx,asc_raised hb hy] at words
  have filtered := congrArg (List.filter (fun d : ℤ => decide (d≤B))) words
  rw [first_block hb n hx,first_block hb n hy] at filtered
  simpa using congrArg bag filtered

theorem raised_orbit {B : ℤ} (hb : 0 < B) {x : Bag} (h : ℕ)
    (safe : ∀ j, ready B ((advance B)^[j] x)) (j : ℕ) :
    (advance ((2*h+1:ℕ)*B))^[j] (raised B (2*h+1) x) = raised B (2*h+1) ((advance B)^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,raised_next hb (safe j)]

theorem raised_period {B : ℤ} (hb : 0 < B) {x : Bag} (h : ℕ)
    (safe : ∀ j, ready B ((advance B)^[j] x)) :
    Function.minimalPeriod (advance ((2*h+1:ℕ)*B)) (raised B (2*h+1) x)=
      Function.minimalPeriod (advance B) x := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro j
  change _^[j] _=_ ↔ _^[j] _=_
  rw [raised_orbit hb h safe j]
  exact ⟨raised_inj hb (safe j).1 (safe 0).1 (2*h),congrArg _⟩

def word (B : ℕ) (x : Bag) := fixed (B+1) (frame B 1 (asc x))
def numeral (B : ℕ) (x : Bag) := Nat.ofDigits (B+1) ((word B x).map Int.toNat)

theorem numeral_digits {B : ℕ} (hb : 0 < B) {x : Bag} (hx : ready B x) :
    KaprekarNatural.digits (B+1) (numeral B x)=word B x := by
  have validWord : valid ((B:ℤ)+1) (word B x) := fixed_valid (by omega) _
  have low : ∀ d∈(word B x).map Int.toNat, d<B+1 := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    have := validWord a ha
    omega
  obtain ⟨tail,endWord⟩ := (subtraction (by exact_mod_cast hb) (s:=1) (by decide) hx.1 (asc_order x) hx.2).2
  change word B x=tail++[(B:ℤ)] at endWord
  have top : ∀ ne : (word B x).map Int.toNat≠[], ((word B x).map Int.toNat).getLast ne≠0 := by
    simp [endWord,Nat.ne_of_gt hb]
  rw [KaprekarNatural.digits,numeral,Nat.digits_ofDigits _ (by omega) _ low top,List.map_map]
  conv_rhs => rw [← List.map_id (word B x)]
  apply List.map_congr_left
  intro d hd
  exact Int.toNat_of_nonneg (validWord d hd).1

private theorem digits_inj {B a b : ℕ} (_hb : 0 < B)
    (e : KaprekarNatural.digits (B+1) a=KaprekarNatural.digits (B+1) b) : a=b := by
  have eq := congrArg (List.map Int.toNat) e
  simp [KaprekarNatural.digits,List.map_map,Function.comp_def] at eq
  exact eq

theorem word_histogram {B : ℕ} (hb : 0 < B) {x : Bag} (hx : ready B x) :
    (word B x).Perm (frame B 1 (asc (advance B x))) := by
  have p := (subtraction (by exact_mod_cast hb) (s:=1) (by decide) hx.1 (asc_order x) hx.2).1
  have q : (reduced B (asc x)).Perm (asc (advance B x)) := Multiset.coe_eq_coe.mp (bag_asc _).symm
  exact p.trans ((q.append_left _).append_right _)

theorem numeral_step {B : ℕ} (hb : 0 < B) {x : Bag}
    (hx : ready B x) (hy : ready B (advance B x)) :
    step (B+1) (numeral B x)=numeral B (advance B x) := by
  apply digits_inj hb
  rw [KaprekarNatural.natural_step (by omega), numeral_digits hb hx, numeral_digits hb hy, ordinary]
  have p := word_histogram hb hx
  have sorted_eq : sorted (word B x) = frame B 1 (asc (advance B x)) :=
    ((List.perm_insertionSort (·≤·) _).trans p).eq_of_pairwise' (List.pairwise_insertionSort _ _)
      (frame_order (by exact_mod_cast hb) 1 hy.1 (asc_order _))
  have sorted_org : sorted (frame B 1 (asc (advance B x))) = frame B 1 (asc (advance B x)) :=
    (List.perm_insertionSort (·≤·) _).eq_of_pairwise' (List.pairwise_insertionSort _ _)
      (frame_order (by exact_mod_cast hb) 1 hy.1 (asc_order _))
  have same : fixed ((B:ℤ)+1) (word B x)=word B (advance B x) := by
    change fixed ((B:ℤ)+1) (word B x)=fixed ((B:ℤ)+1) (frame B 1 (asc (advance B x)))
    simp only [fixed,sorted_eq,sorted_org,p.length_eq]
  obtain ⟨t,last⟩ := (subtraction (by exact_mod_cast hb) (s:=1) (by decide) hy.1 (asc_order _) hy.2).2
  change word B (advance B x)=t++[(B:ℤ)] at last
  push_cast
  rw [same,last]
  simp [trim,Nat.ne_of_gt hb]

theorem numeral_iterate {B : ℕ} (hb : 0 < B) {x : Bag} (safe : ∀ j, ready B ((advance B)^[j] x)) (j : ℕ) :
    (step (B+1))^[j] (numeral B x)=numeral B ((advance B)^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,numeral_step hb (safe j)
      (by simpa only [Function.iterate_succ_apply'] using safe (j+1))]

theorem numeral_period {B : ℕ} (hb : 0 < B) {x : Bag} {r : ℕ} (hr : 0 < r)
    (ret : Function.IsPeriodicPt (advance B) r x) (safe : ∀ j, ready B ((advance B)^[j] x)) :
    Function.minimalPeriod (step (B+1)) (numeral B x)=Function.minimalPeriod (advance B) x := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro j
  change _^[j] _=_ ↔ _^[j] _=_
  rw [numeral_iterate hb safe]
  constructor
  · intro e
    have dg := congrArg (KaprekarNatural.digits (B+1)) e
    have hx : ready B x := safe 0
    rw [numeral_digits hb (safe j),numeral_digits hb hx] at dg
    have xh := word_histogram hb hx
    have yh := word_histogram hb (safe j)
    rw [dg] at yh
    have eq := Multiset.coe_eq_coe.mpr (yh.symm.trans xh)
    change ({0}:Bag)+bag (asc (advance B ((advance B)^[j] x))) + {(B:ℤ)} =
      ({0}:Bag)+bag (asc (advance B x)) + {(B:ℤ)} at eq
    exact (ret.apply_iterate j).eq_of_apply_eq_same ret hr (by simpa using eq)
  · exact congrArg _

theorem numeral_width {B : ℕ} (hb : 0 < B) {x : Bag} (hx : ready B x) :
    (Nat.digits (B+1) (numeral B x)).length=x.card+2 := by
  have h := congrArg List.length (numeral_digits hb hx)
  simpa [KaprekarNatural.digits,word,fixed,places_length,frame,asc] using h

theorem raised_card (B : ℤ) (t : ℕ) (x : Bag) : (raised B t x).card=t*x.card := by
  simp [raised,layers,List.length_flatMap,asc]

end LiftOrbit
