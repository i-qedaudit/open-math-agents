import NineEvenDescent

/-! A coordinatewise even periodic core descends to the previously certified half-mass catalogue. -/
namespace NineHalfCatalog
open KaprekarDigits RegularCycleCore PeriodicCoreFrame NinePeriodicCensus NineWidthCore NineCensusCheck
open NineCensusTable NineCensusVerified NineCensusHeight NineEvenCandidates NineEvenDescent NineArithmeticStep NineHomogeneousCore

theorem half_mass {r : Row} (ev : evenRow r) : 2*mass (divide 2 r)=mass r := by
  have h := congrArg mass (recover ev)
  rwa [total] at h

theorem half_pos {r : Row} (ev : evenRow r) (p : positive r) : positive (divide 2 r) := by
  apply (pos_dilate (q:=2) (by decide) _).mp
  rwa [recover ev]

theorem half_edge {r y : Row} (hr : evenRow r) (hy : evenRow y) (e : edge r=some y) :
    edge (divide 2 r)=some (divide 2 y) := by
  rw [←recover hr,edge_dilate (by decide)] at e
  cases h : edge (divide 2 r) with
  | none => simp [h] at e
  | some z =>
    simp only [h,Option.map_some,Option.some.injEq] at e
    exact congrArg some (half_injective (e.trans (recover hy).symm))

theorem catalogue {n : ℕ} (cycle : RegularCycle 8 n) (bound : mass (row n)≤66)
    (ev : evenRow (row n)) : listed (divide 2 (row n))=true := by
  let x := fun j : ℕ => row ((step 9)^[j] n)
  have edges (j : ℕ) : edge (x j)=some (x (j+1)) := by
    dsimp only [x]
    rw [Function.iterate_succ_apply']
    exact regular_edge (at_iterate cycle j)
  have allEven (j : ℕ) : evenRow (x j) := by
    induction j with
    | zero => exact ev
    | succ j ih => exact stays_even ih (edges j)
  let v := fun j => divide 2 (x j)
  have smaller (j : ℕ) : mass (v j)≤33 := by
    have h := half_mass (allEven j)
    have a : mass (x j)=mass (row n) := orbit_mass cycle j
    change mass (divide 2 (x j))≤33
    omega
  have progress (j : ℕ) : height (v (j+1))<height (v j) ∨
      (height (v (j+1))=height (v j) ∧ listed (v j)=true) := by
    have check := verified _ (half_pos (allEven j) (positive_at (at_iterate cycle j))) (smaller j)
    apply descends check
    rw [←edge_eq]
    exact half_edge (allEven j) (allEven (j+1)) (edges j)
  have down : Antitone (fun j => height (v j)) := by
    apply antitone_nat_of_succ_le
    intro j
    rcases progress j with h|⟨h,_⟩ <;> omega
  obtain ⟨k,kp,ret⟩ := cycle.1
  have back : v k=v 0 := congrArg (fun a => divide 2 (row a)) ret.eq
  have le := down (show 1≤k by omega)
  change height (v k)≤height (v 1) at le
  rw [back] at le
  rcases progress 0 with h|⟨_,yes⟩
  · exact False.elim (lt_irrefl _ (lt_of_lt_of_le (show height (v 1)<height (v 0) from h) le))
  · exact yes

theorem marked_double {n : ℕ} (cycle : RegularCycle 8 n) (bound : mass (row n)≤66)
    (even : evenRow (row n)) (fail : ¬FixedCounter.inequality 9 n) : row n=dilate 2 NineCensusCuts.marked := by
  have hit : NineCensusCuts.tied (row n)=true := (NineCensusCuts.digit_tie cycle).mp fail
  rw [←recover even] at hit
  have smaller := half_mass even
  have mark := NineCensusCuts.unique (by omega : mass (divide 2 (row n))≤33)
    (catalogue cycle bound even) ((tied_dilate (by decide) _).mp hit)
  exact (recover even).symm.trans (congrArg (dilate 2) mark)

end NineHalfCatalog
