import NineCensusCheck
import DyadicCycleCuts

/-! A bounded periodic orbit cannot have an edge of strict descent in a certified height. -/
namespace NinePeriodicCensus
open KaprekarDigits RegularCycleCore PeriodicCoreFrame NineWidthCore NineCensusCheck NineCensusHeight NineCensusTable
open OddFixedFrame

def row (n : ℕ) := read (core 8 n)

theorem row_card {n : ℕ} (cycle : RegularCycle 8 n) : (core 8 n).card=mass (row n) :=
  (congrArg Multiset.card (represents cycle)).trans (NineTable.card_profile ..)

theorem mass_bound {n : ℕ} (cycle : RegularCycle 8 n) (small : (Nat.digits 9 n).length≤35) :
    mass (row n)≤33 := by
  have zeros := (cycle.2 0).1 0 (by decide) (by decide)
  change 0<(hist 8 n).count 0 at zeros
  have width := PeriodicCoreFrame.width (by decide) cycle
  rw [row_card cycle] at width
  change (Nat.digits 9 n).length=_ at width
  omega

theorem orbit_mass {n : ℕ} (cycle : RegularCycle 8 n) (j : ℕ) :
    mass (row ((step 9)^[j] n))=mass (row n) := by
  rw [←row_card (at_iterate cycle j),orbit (by decide) cycle,DyadicCycleCuts.iterate_card,row_card cycle]

theorem complete (cert : ∀ r, positive r → mass r≤33 → localCheck r=true)
    {n : ℕ} (cycle : RegularCycle 8 n) (small : mass (row n)≤33) :
    listed (row n)=true := by
  let seq := fun j : ℕ => row ((step 9)^[j] n)
  have progress (j : ℕ) : height (seq (j+1))<height (seq j) ∨
      (height (seq (j+1))=height (seq j) ∧ listed (seq j)=true) := by
    have regular := at_iterate cycle j
    have bound := (orbit_mass cycle j).le.trans small
    have check := cert _ (positive_at regular) bound
    dsimp only [seq]
    rw [Function.iterate_succ_apply']
    exact descends check (step_at regular)
  have decreasing : Antitone (fun j => height (seq j)) := by
    apply antitone_nat_of_succ_le
    intro j
    rcases progress j with h|⟨h,_⟩ <;> omega
  obtain ⟨k,pos,ret⟩ := cycle.1
  have back : seq k=row n := congrArg row ret.eq
  have le := decreasing (show 1≤k by omega)
  change height (seq k)≤height (seq 1) at le
  rw [back] at le
  rcases progress 0 with lt|⟨_,yes⟩
  · change height (seq 1)<height (row n) at lt
    omega
  · exact yes

end NinePeriodicCensus
