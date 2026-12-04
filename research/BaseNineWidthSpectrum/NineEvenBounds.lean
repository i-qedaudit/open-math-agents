import NineEvenFamily
import NineHalfCatalog

/-! Recover the concrete histogram and periodic integer at the first possible doubled width. -/
namespace NineEvenBounds
open NineWidthCore NinePeriodicCensus OddFixedFrame RegularCycleCore PeriodicCoreFrame
open NineEvenCandidates NineCensusCuts NineHomogeneousCore NineEvenFamily

theorem weight {n : ℕ} (cy : RegularCycle 8 n) :
    (Nat.digits 9 n).length=mass (row n)+2*(hist 8 n).count 0 := by
  have eq := PeriodicCoreFrame.width (by decide) cy
  rw [row_card cy] at eq
  exact eq.trans (Nat.add_comm _ _)

theorem zero_pos {n : ℕ} (cy : RegularCycle 8 n) : 0<(hist 8 n).count 0 := (cy.2 0).1 0 (by decide) (by decide)

theorem even_mass {n : ℕ} (cy : RegularCycle 8 n) (ev : Even (Nat.digits 9 n).length) :
    mass (row n)%2=0 := by
  obtain ⟨k,hk⟩ := ev
  have eq := weight cy
  omega

theorem max_mass {n : ℕ} (cy : RegularCycle 8 n) (atMost : (Nat.digits 9 n).length≤68) :
    mass (row n)≤66 := by
  have eq := weight cy
  have pos := zero_pos cy
  omega

theorem frame_zeros {r : Row} {n s : ℕ} (h : hist 8 n=outer 8 s (decode r)) : (hist 8 n).count 0=s := by
  simp [h,outer,decode,NineTable.profile,Multiset.count_nsmul]

theorem read_frame {r : Row} {n s : ℕ} (h : hist 8 n=outer 8 s (decode r)) : row n=r := by
  exact (congrArg read (PeriodicCoreFrame.identifies h (frame_zeros h))).trans (read_decode r)

theorem frame_of_double {n : ℕ} (cy : RegularCycle 8 n) (atMost : (Nat.digits 9 n).length≤68)
    (ev : evenRow (row n)) (fail : ¬FixedCounter.inequality 9 n) :
    hist 8 n=outer 8 1 (decode (dilate 2 marked)) := by
  have mark := NineHalfCatalog.marked_double cy (max_mass cy atMost) ev fail
  have w := weight cy
  rw [mark,total] at w
  have size : mass marked=33 := rfl
  rw [size] at w
  have pos := zero_pos cy
  have one : (hist 8 n).count 0=1 := by omega
  have shape : core 8 n=decode (row n) := represents cy
  rw [mark] at shape
  simpa only [one,shape] using (form (by decide) cy).2.1

theorem unique_double {n : ℕ} (cy : RegularCycle 8 n) (atMost : (Nat.digits 9 n).length≤68)
    (ev : evenRow (row n)) : ¬FixedCounter.inequality 9 n ↔ n=NineEvenFamily.n68 := by
  have w := NineEvenFamily.literal
  constructor
  · intro bad
    exact NineScaledRegular.periodic_unique cy w.1 ((frame_of_double cy atMost ev bad).trans w.2.1.symm)
  · rintro rfl
    exact w.2.2.2.2.2.1

end NineEvenBounds
