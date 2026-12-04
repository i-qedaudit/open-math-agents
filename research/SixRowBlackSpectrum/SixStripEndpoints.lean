import SixColumnCoding
import SixStripSeams

/-! Read the end margins and interval endpoints of a line from its finite column masks. -/
namespace SixStripEndpoints
open SixStripBits SixStripSeams SixColumnCoding SixStripData

def Prefix (v : Fin 3 → Bool) := (v 0=true → v 1=true) ∧ (v 1=true → v 2=true)
instance (v : Fin 3 → Bool) : Decidable (Prefix v) := by unfold Prefix; infer_instance
def width (v : Fin 3 → Bool) := if v 0 then 0 else if v 1 then 1 else if v 2 then 2 else 3
def lower (v : Fin 4 → Bool) := if !v 0 then 0 else if !v 1 then 1 else if !v 2 then 2 else 3
def upper (v : Fin 4 → Bool) := if !v 3 then 3 else if !v 2 then 2 else if !v 1 then 1 else 0

theorem prefix_iff : ∀ v : Fin 3 → Bool, Prefix v ↔ ∀ d : Fin 3, v d=false ↔ (d:ℕ)<width v := by decide
theorem width_le : ∀ v : Fin 3 → Bool, width v ≤ 3 := by decide
theorem interval_iff : ∀ v : Fin 4 → Bool, HasInterval v ↔
    lower v ≤ upper v ∧ upper v<4 ∧ ∀ d : Fin 4, v d=false ↔ lower v ≤ d ∧ (d:ℕ) ≤ upper v := by decide
theorem next_iff : ∀ p q : Fin 4 → Bool, HasInterval p → HasInterval q →
    (Forward p q ↔ upper p ≤ lower q) := by decide
theorem first_iff : ∀ p : Fin 3 → Bool, ∀ q : Fin 4 → Bool, Prefix p → HasInterval q →
    ((∀ d : Fin 3, p d=false → q ⟨d,by have := d.isLt; omega⟩=true) ↔ width p ≤ lower q) := by decide

theorem reverse_lower : ∀ v : Fin 4 → Bool, HasInterval v →
    lower (fun d => v (reversePos d))=3-upper v := by decide

def border (f : ℕ) (i : Fin 6) (d : Fin 3) := bit f i d
def slice (x : ℕ) (i : Fin 6) (d : Fin 4) := bit x i d

theorem opposite_lower {x : ℕ} {i : Fin 6} (h : HasInterval (slice x (reverseRow i))) :
    lower (slice (reflect x) i)=3-upper (slice x (reverseRow i)) := by
  have eq : slice (reflect x) i=fun d => slice x (reverseRow i) (reversePos d) :=
    funext (fun d => reflect_bit x i d)
  rw [eq]
  exact reverse_lower _ h

theorem margin {f : ℕ} (ok : frameOK f=true) (i : Fin 6) (d : Fin 3) :
    bit f i d=false ↔ (d:ℕ)<width (border f i) := (prefix_iff (border f i)).mp ((frame_semantics _).mp ok i) d

end SixStripEndpoints
