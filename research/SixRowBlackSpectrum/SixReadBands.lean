import SixStripEndpoints
import SixStripBoard

/-! Recover the unique boundary widths and interval endpoints from each actual saturated row. -/
namespace SixReadBands
open SixBandProfile SixStripEndpoints SixStripBits BlackBands
open WeakLines (Line)

def frontWord (w : Line) (d : Fin 3) := w d
def bandWord (w : Line) (t : ℕ) (d : Fin 4) := w (index t d)
def reverseEnd (s : ℕ) (w : Line) (d : Fin 3) := w (3+4*s+(2-(d:ℕ)))

theorem unique_prefix : ∀ v : Fin 3 → Bool, ∀ a : Fin 4,
    (∀ d : Fin 3, v d=false ↔ (d:ℕ)<a) → Prefix v ∧ width v=a := by decide
theorem unique_interval : ∀ v : Fin 4 → Bool, ∀ l u : Fin 4, l ≤ u →
    (∀ d : Fin 4, v d=false ↔ l ≤ d ∧ d ≤ u) → HasInterval v ∧ lower v=l ∧ upper v=u := by decide
theorem unique_suffix : ∀ v : Fin 3 → Bool, ∀ b : Fin 4,
    (∀ d : Fin 3, v d=false ↔ (b:ℕ) ≤ 2-d) → Prefix v ∧ width v=3-b := by decide

theorem read_front {s : ℕ} {w : Line} {b : Bands s} (h : Records b w) :
    Prefix (frontWord w) ∧ width (frontWord w)=b.first :=
  unique_prefix _ ⟨b.first,by have := b.ends; omega⟩ (fun d => h.1 d d.isLt)

theorem read_interval {s : ℕ} {w : Line} {b : Bands s} (h : Records b w) {t : ℕ} (ht : t<s) :
    HasInterval (bandWord w t) ∧ lower (bandWord w t)=b.lower t ∧ upper (bandWord w t)=b.upper t := by
  obtain ⟨le,up⟩ := b.interval t ht
  exact unique_interval _ ⟨b.lower t,by omega⟩ ⟨b.upper t,by omega⟩ le (fun d => h.2.1 t ht d d.isLt)

theorem read_suffix {s : ℕ} {w : Line} {b : Bands s} (h : Records b w) :
    Prefix (reverseEnd s w) ∧ width (reverseEnd s w)=3-b.final :=
  unique_suffix _ ⟨b.final,by have := b.ends; omega⟩ (fun d => h.2.2 (2-(d:ℕ)) (by omega))

end SixReadBands
