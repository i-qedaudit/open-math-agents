import RigidityProfile
import RigidityRuns

/-! In a saturated line each four-cell separator band contains a nonempty closed interval of black cells. -/
namespace SixBandProfile
open RigidityProfile BlackBands
open WeakLines (Line)

theorem front {s : ℕ} {w : Line} {p : Profile s} (reads : Reads p w) {j : ℕ} (hj : j<3) :
    w j=false ↔ j<p.first 0 := by
  have room := p.room 0 (by omega)
  have known := reads j (by unfold dim; omega)
  have white : w j=true ↔ p.first 0 ≤ j := by
    rw [known]
    constructor
    · rintro ⟨i,hi,lo,up⟩
      have e : i=0 := by omega
      subst i
      omega
    · intro lo
      exact ⟨0,by omega,by simpa using lo,by omega⟩
  cases h : w j <;> simp_all

theorem back {s : ℕ} {w : Line} {p : Profile s} (reads : Reads p w) {d : ℕ} (hd : d<3) :
    w (3+4*s+d)=false ↔ p.last s ≤ d := by
  have room := p.room s le_rfl
  have known := reads (3+4*s+d) (by unfold dim; omega)
  have white : w (3+4*s+d)=true ↔ d<p.last s := by
    rw [known]
    constructor
    · rintro ⟨i,hi,lo,up⟩
      have rr := p.room i hi
      have eq : i=s := by omega
      subst i
      omega
    · intro lo
      exact ⟨s,le_rfl,by omega,by omega⟩
  cases h : w (3+4*s+d) <;> simp_all

theorem interval {s t d : ℕ} {w : Line} {p : Profile s} (reads : Reads p w)
    (ht : t<s) (hd : d<4) :
    w (index t d)=false ↔ p.last t ≤ d ∧ d ≤ p.first (t+1) := by
  have rt := p.room t (by omega)
  have rn := p.room (t+1) (by omega)
  have white : w (index t d)=true ↔ d<p.last t ∨ p.first (t+1)<d := by
    rw [reads _ (index_bound ht hd)]
    unfold index
    constructor
    · rintro ⟨i,hi,lo,up⟩
      have rr := p.room i hi
      rcases (show i=t ∨ i=t+1 by omega) with rfl|rfl <;> omega
    · rintro (lo|hi)
      · exact ⟨t,by omega,by omega,by omega⟩
      · exact ⟨t+1,by omega,by omega,by omega⟩
  cases h : w (index t d) <;> simp_all
  omega

structure Bands (s : ℕ) where
  first : ℕ
  final : ℕ
  lower : ℕ → ℕ
  upper : ℕ → ℕ
  ends : first ≤ 3 ∧ final ≤ 3
  interval : ∀ t<s, lower t ≤ upper t ∧ upper t ≤ 3
  join : ∀ t<s, (if t=0 then first else upper (t-1)) ≤ lower t
  atEnd : (if s=0 then first else upper (s-1)) ≤ final

def Bands.toProfile {s : ℕ} (b : Bands s) : Profile s where
  first i := if i=0 then b.first else b.upper (i-1)
  last i := if i=s then b.final else b.lower i
  room := by
    intro i hi
    by_cases last : i=s
    · subst i; exact ⟨by simpa using b.atEnd,by simpa using b.ends.2⟩
    · simp only [if_neg last]
      exact ⟨b.join i (by omega),((b.interval i (by omega)).1.trans (b.interval i (by omega)).2)⟩
  gap := by
    intro i hi
    simp only [if_neg (by omega : i ≠ s),Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
    exact (b.interval i hi).1

def Bands.ofProfile {s : ℕ} (p : Profile s) : Bands s where
  first := p.first 0
  final := p.last s
  lower t := p.last t
  upper t := p.first (t+1)
  ends := ⟨(p.room 0 (by omega)).1.trans (p.room 0 (by omega)).2,(p.room s le_rfl).2⟩
  interval := by
    intro t ht
    have room := p.room (t+1) (by omega)
    exact ⟨p.gap t ht,room.1.trans room.2⟩
  join := by
    intro t ht
    split_ifs with z
    · subst t; exact (p.room 0 (by omega)).1
    · rw [show t-1+1=t by omega]; exact (p.room t (by omega)).1
  atEnd := by
    split_ifs with z
    · subst s; exact (p.room 0 le_rfl).1
    · rw [show s-1+1=s by omega]; exact (p.room s le_rfl).1

/-- No off-board entries are used by the finite strip representation. -/
def Records {s : ℕ} (b : Bands s) (w : Line) := (∀ d<3, w d=false ↔ d<b.first) ∧
  (∀ t<s, ∀ d<4, w (index t d)=false ↔ b.lower t ≤ d ∧ d ≤ b.upper t) ∧
  (∀ d<3, w (3+4*s+d)=false ↔ b.final ≤ d)

theorem from_reads {s : ℕ} {w : Line} {p : Profile s} (reads : Reads p w) :
    Records (Bands.ofProfile p) w := ⟨fun _ => front reads,fun _ ht _ => interval reads ht,fun _ => back reads⟩

theorem ideal {s : ℕ} (b : Bands s) : ∃ w : Line, Reads b.toProfile w ∧ Records b w := by
  classical
  let p := b.toProfile
  let w : Line := fun j => decide (∃ i ≤ s, 4*i+p.first i ≤ j ∧ j<4*i+3+p.last i)
  have reads : Reads p w := by intro j _; exact decide_eq_true_iff
  refine ⟨w,reads,fun d hd => ?_,fun t ht d hd => ?_,fun d hd => ?_⟩
  · simpa [p,Bands.toProfile] using front reads hd
  · simpa [p,Bands.toProfile,show t ≠ s by omega] using interval reads ht hd
  · simpa [p,Bands.toProfile] using back reads hd

theorem realize {s : ℕ} {b : Bands s} {w : Line} (records : Records b w) :
    RectLines.Minimum 3 (dim s) w ∧ WeakLines.count (dim s) w=s+1 := by
  obtain ⟨v,reads,describes⟩ := ideal b
  apply RigidityRuns.realize (p:=b.toProfile)
  intro j hj
  have same : w j=v j := by
    suffices (w j=false ↔ v j=false) by cases l : w j <;> cases r : v j <;> simp_all
    by_cases left : j<3
    · exact (records.1 j left).trans (describes.1 j left).symm
    by_cases right : 3+4*s ≤ j
    · let d := j-(3+4*s)
      have hd : d<3 := by dsimp [d]; unfold dim at hj; omega
      have eq : 3+4*s+d=j := by dsimp [d]; omega
      exact eq ▸ (records.2.2 d hd).trans (describes.2.2 d hd).symm
    · let t := (j-3)/4
      let d := (j-3)%4
      have eq : index t d=j := by dsimp [index,t,d]; omega
      have ht : t<s := by dsimp [t]; omega
      have hd : d<4 := Nat.mod_lt _ (by decide)
      exact eq ▸ (records.2.1 _ ht _ hd).trans (describes.2.1 _ ht _ hd).symm
  rw [same]
  exact reads j hj

end SixBandProfile
