import KaprekarFiberLarge

/-! The complete histogram multiplicity distribution depends on width only through its half. -/
namespace KaprekarFiberSpectrum
open KaprekarHistograms KaprekarImageWords KaprekarImageCodes KaprekarImageUniqueness
open KaprekarFiberHistogram KaprekarFiberSizes KaprekarFiberIntegers

def level (b : ℕ) (pad : Bool) (w t : ℕ) :=
  {h : Hist b | h∈wordImage b pad w ∧ (fiber b pad w h).ncard=t}

private def codes (b w t : ℕ) := {c : Code | admissible b w c ∧ weight b c=t}

private theorem same_admissible (b : ℕ) {w v : ℕ} (eq : w/2=v/2) (c : Code) :
    admissible b w c ↔ admissible b v c := by
  cases c with
  | flat => rfl
  | one j => simp only [admissible]; omega
  | many a d p =>
    have cap : 2*(p.card+2)≤w ↔ 2*(p.card+2)≤v := by omega
    simp only [admissible,cap]

private theorem bij {b : ℕ} (hb : 2≤b) (pad : Bool) (w t : ℕ) :
    Set.BijOn (value b pad w) (codes b w t) (level b pad w t) := by
  refine ⟨fun c hc => ⟨(canonical hb pad w _).mpr ⟨c,hc.1,rfl⟩,(count_fiber hb pad hc.1).trans hc.2⟩,
    (injective hb pad).mono (fun _ hc => hc.1),?_⟩
  intro h hh
  obtain ⟨c,hc,rfl⟩ := (canonical hb pad w h).mp hh.1
  exact ⟨c,⟨hc,(count_fiber hb pad hc).symm.trans hh.2⟩,rfl⟩

theorem equal_spectrum {b w v : ℕ} (hb : 2≤b) (pad pad' : Bool) (eq : w/2=v/2) (t : ℕ) :
    (level b pad w t).ncard=(level b pad' v t).ncard := by
  have same : codes b w t=codes b v t := by
    ext c; exact and_congr_left (fun _ => same_admissible b eq c)
  rw [← (bij hb pad w t).ncard_eq,← (bij hb pad' v t).ncard_eq,same]

theorem ordinary_level {b : ℕ} (hb : 2≤b) (w t : ℕ) :
    {h ∈ integerImage b w | (integerFiber b w h).ncard=t}=level b false w t := by
  ext h
  rw [integer_image hb]
  exact and_congr_right (fun _ => by rw [(positional_bijection hb w h).ncard_eq])

end KaprekarFiberSpectrum
