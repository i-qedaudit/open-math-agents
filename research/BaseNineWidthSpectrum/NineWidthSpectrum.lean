import NineEvenCensus

/-! Exact digit widths at which a regular base-nine cycle has a cumulative tie. -/
namespace NineWidthSpectrum
open KaprekarDigits RegularCycleCore NineEvenBounds NineEvenFamily

def occurs (W : ℕ) : Prop :=
  ∃ n : ℕ, RegularCycle 8 n ∧ (Nat.digits 9 n).length=W ∧ ¬FixedCounter.inequality 9 n

/-- The only tied member at any even width through 68 is the displayed 68-digit integer. -/
theorem unique_even {n : ℕ} (cy : RegularCycle 8 n) (ev : Even (Nat.digits 9 n).length)
    (small : (Nat.digits 9 n).length≤68) : ¬FixedCounter.inequality 9 n ↔ n=n68 :=
  unique_double cy small (NineEvenCertificate.even_coordinates cy (even_mass cy ev) (max_mass cy small))

theorem even_widths {W : ℕ} (ev : Even W) : occurs W ↔ 68≤W := by
  constructor
  · rintro ⟨n,cy,width,bad⟩
    by_contra! lt
    have equal : n=n68 := (unique_even cy (width ▸ ev) (by omega)).mp bad
    rw [equal] at width
    have h := literal.2.2.1
    omega
  · intro le
    obtain ⟨k,e⟩ := ev
    have hs : 0<k-33 := by omega
    have h := family (q:=2) (by decide) hs
    exact ⟨_,h.1,by have := h.2.2.1; omega,h.2.2.2.2.2.1⟩

theorem first_even : IsLeast {W : ℕ | Even W ∧ occurs W} 68 := by
  refine ⟨⟨by decide,(even_widths (by decide)).mpr le_rfl⟩,?_⟩
  rintro W ⟨ev,yes⟩
  exact (even_widths ev).mp yes

theorem spectrum (W : ℕ) :
    occurs W ↔ (Odd W ∧ 35≤W) ∨ (Even W ∧ 68≤W) := by
  constructor
  · intro h
    rcases Nat.even_or_odd W with ev|od
    · exact Or.inr ⟨ev,(even_widths ev).mp h⟩
    · exact Or.inl ⟨od,(NineOddWidths.odd_spectrum od).mp h⟩
  · rintro (⟨od,lo⟩|⟨ev,lo⟩)
    · exact (NineOddWidths.odd_spectrum od).mpr lo
    · exact (even_widths ev).mpr lo

theorem last_missing : IsGreatest {W : ℕ | ¬occurs W} 66 := by
  constructor
  · intro h
    rcases (spectrum 66).mp h with ⟨⟨k,e⟩,_⟩|⟨_,le⟩ <;> omega
  · rintro W miss
    by_contra! gt
    apply miss
    apply (spectrum W).mpr
    rcases Nat.even_or_odd W with ev|od
    · obtain ⟨k,e⟩ := ev
      exact Or.inr ⟨⟨k,e⟩,by omega⟩
    · exact Or.inl ⟨od,by omega⟩

end NineWidthSpectrum
