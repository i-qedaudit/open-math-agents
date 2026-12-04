import RepeatedCutCard
import PositiveCoreCuts

/-! Exact effect of a digit-block lift on the equalities in Kay and Downes-Ward (15). -/
namespace KaprekarLiftLaw
open LiftCore LiftBags LiftOrbit OddFixedFrame KaprekarCutPairs KaprekarCoreCuts RepeatedCutPairs

theorem midpoint_iff (B : ℕ) (x : Bag) :
    (diagonals B x.card (corePrefix x)).Nonempty ↔ ∃ a : ℕ, a<B ∧ 2*corePrefix x a=x.card := by
  constructor
  · rintro ⟨⟨a,b⟩,mem⟩
    obtain ⟨p,eq⟩ := Finset.mem_filter.mp mem
    change a=b at eq
    subst b
    obtain ⟨_,lt,sum⟩ := mem_pairs.mp p
    exact ⟨a,lt,by omega⟩
  · rintro ⟨a,lt,eq⟩
    exact ⟨(a,a),Finset.mem_filter.mpr ⟨mem_pairs.mpr ⟨le_rfl,lt,by omega⟩,rfl⟩⟩

theorem classification {B t s n : ℕ} (hb : 0<B) {x : Bag} (bd : bounded B (asc x))
    (one : 0<x.count 1) (top : 0<x.count (B:ℤ)) (form : hist (t*B) n=outer (t*B) s (raised B t x)) :
    digitPairs (t*B) n=boundaries B t ∪ across B x.card t (corePrefix x) ∪ central B x.card t (corePrefix x) := by
  rw [lifted_pairs hb bd form,all_pairs hb (bounds bd one top)]

theorem counts {B t s n : ℕ} (hb : 0<B) {x : Bag} (bd : bounded B (asc x))
    (full : ∀ j : ℕ, 0<j → j≤B → 0<x.count (j:ℤ)) (form : hist (t*B) n=outer (t*B) s (raised B t x)) :
    let d := (pairs B x.card (corePrefix x)).card
    let mid := (diagonals B x.card (corePrefix x)).Nonempty
    (digitPairs (t*B) n).card=t*d+(if mid then 0 else t/2) := by
  have one : 0 < x.count 1 := by simpa only [Nat.cast_one] using full 1 (by decide) hb
  let diag := diagonals B x.card (corePrefix x)
  have h := RepeatedCutCard.count_formula hb (bounds bd one (full B hb le_rfl)) t
  have lim := PositiveCoreCuts.diagonal_le_one full
  rw [lifted_pairs hb bd form]
  change (pairs (t*B) (t*x.card) (repeated B x.card (corePrefix x))).card=
    t*(pairs B x.card (corePrefix x)).card+(if diag.Nonempty then 0 else t/2)
  change _+t/2*diag.card=_ at h
  change diag.card≤1 at lim
  by_cases mid : diag.Nonempty
  · rw [if_pos mid]
    have eq : diag.card=1 := Nat.le_antisymm lim (Finset.card_pos.mpr mid)
    rw [eq,Nat.mul_one] at h
    omega
  · rw [if_neg mid]
    rw [Finset.not_nonempty_iff_eq_empty.mp mid,Finset.card_empty,Nat.mul_zero,Nat.add_zero] at h
    exact h

/-- Division by the number of blocks recovers the original tie count from the lifted integer. -/
theorem quotient_remainder {B t s z n m : ℕ} (hb : 0<B) (ht : 0<t) {x : Bag}
    (bd : bounded B (asc x)) (full : ∀ j : ℕ, 0<j → j≤B → 0<x.count (j:ℤ))
    (original : hist B n=outer B s x) (lift : hist (t*B) m=outer (t*B) z (raised B t x)) :
    let d := (digitPairs (t*B) m).card
    d/t=(digitPairs B n).card ∧
      d%t=(if (diagonals B x.card (corePrefix x)).Nonempty then 0 else t/2) := by
  let k := (pairs B x.card (corePrefix x)).card
  let e := if (diagonals B x.card (corePrefix x)).Nonempty then 0 else t/2
  have le : e<t := by dsimp only [e]; split_ifs <;> omega
  have eq : (digitPairs (t*B) m).card=k*t+e := by
    simpa only [k,e,Nat.mul_comm k t] using counts hb bd full lift
  dsimp only
  rw [eq,frame_pairs original]
  exact coordinates k le

end KaprekarLiftLaw
