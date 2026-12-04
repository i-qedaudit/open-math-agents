import RigidityClauses

/-! The finite row clauses follow from the ordered endpoint data of a projected line. -/
namespace RigidityLineClauses
open BlackBands RigidityProfile RigidityClauses
open WeakLines (Line)

def word (long : Bool) (a b c d e f j : ℕ) := decide
  ((a ≤ j ∧ j<3+b) ∨ (4+c ≤ j ∧ j<7+d) ∨ (long=true ∧ 8+e ≤ j ∧ j<11+f))

theorem short_table : ∀ a b c d : Fin 4, a ≤ b → b ≤ c → c ≤ d →
    shortClauses.all (eval (word false a b c d 0 0))=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem long_table : ∀ a b c d e f : Fin 4, a ≤ b → b ≤ c → c ≤ d → d ≤ e → e ≤ f →
    longClauses.all (eval (word true a b c d e f))=true := by decide +kernel

theorem fits_short (p : Profile 1) {w : Line} (hw : Reads p w) {j : ℕ} (hj : j<dim 1) :
    w j=word false (p.first 0) (p.last 0) (p.first 1) (p.last 1) 0 0 j := by
  apply Bool.eq_iff_iff.mpr
  rw [hw j hj]
  simp only [word,Bool.false_eq_true,false_and,or_false,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,lo,up⟩
    interval_cases i
    · exact Or.inl ⟨by simpa using lo,up⟩
    · exact Or.inr ⟨lo,up⟩
  · rintro (⟨lo,up⟩|⟨lo,up⟩)
    · exact ⟨0,by decide,by simpa using lo,up⟩
    · exact ⟨1,by decide,lo,up⟩

theorem fits_long (p : Profile 2) {w : Line} (hw : Reads p w) {j : ℕ} (hj : j<dim 2) :
    w j=word true (p.first 0) (p.last 0) (p.first 1) (p.last 1) (p.first 2) (p.last 2) j := by
  apply Bool.eq_iff_iff.mpr
  rw [hw j hj]
  simp only [word,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,lo,up⟩
    interval_cases i
    · exact Or.inl ⟨by simpa using lo,up⟩
    · exact Or.inr (Or.inl ⟨lo,up⟩)
    · exact Or.inr (Or.inr ⟨lo,up⟩)
  · rintro (⟨lo,up⟩|⟨lo,up⟩|⟨lo,up⟩)
    · exact ⟨0,by decide,by simpa using lo,up⟩
    · exact ⟨1,by decide,lo,up⟩
    · exact ⟨2,by decide,lo,up⟩

theorem clause_bound {n : ℕ} (size : n=10 ∨ n=14) {c : Clause} (hc : c ∈ lineClauses n)
    {l : Literal} (hl : l ∈ c) : l.1<n := by
  rcases size with rfl|rfl
  · exact (by decide : ∀ c ∈ lineClauses 10, ∀ l ∈ c, l.1<10) c hc l hl
  · exact (by decide : ∀ c ∈ lineClauses 14, ∀ l ∈ c, l.1<14) c hc l hl

theorem transfer {n : ℕ} {a b : Line} (size : n=10 ∨ n=14)
    (same : ∀ j<n, a j=b j) (valid : (lineClauses n).all (eval b)=true)
    {c : Clause} (hc : c ∈ lineClauses n) : Satisfies a c := by
  obtain ⟨l,hl,eq⟩ := (eval_iff b c).mp (List.all_eq_true.mp valid c hc)
  exact ⟨l,hl,(same _ (clause_bound size hc hl)).trans eq⟩

theorem clauses_of_profile {s : ℕ} (size : s=1 ∨ s=2) {p : Profile s} {w : Line} (hw : Reads p w)
    {c : Clause} (hc : c ∈ lineClauses (dim s)) : Satisfies w c := by
  rcases size with rfl|rfl
  · have h0 := p.room 0 (by decide)
    have h1 := p.room 1 (by decide)
    have gap := p.gap 0 (by decide)
    have check := short_table ⟨p.first 0,by omega⟩ ⟨p.last 0,by omega⟩
      ⟨p.first 1,by omega⟩ ⟨p.last 1,by omega⟩ h0.1 gap h1.1
    exact transfer (Or.inl rfl) (fun _ hj => fits_short p hw hj) check hc
  · have h0 := p.room 0 (by decide)
    have h1 := p.room 1 (by decide)
    have h2 := p.room 2 (by decide)
    have g0 := p.gap 0 (by decide)
    have g1 := p.gap 1 (by decide)
    have check := long_table ⟨p.first 0,by omega⟩ ⟨p.last 0,by omega⟩
      ⟨p.first 1,by omega⟩ ⟨p.last 1,by omega⟩ ⟨p.first 2,by omega⟩ ⟨p.last 2,by omega⟩
      h0.1 g0 h1.1 g1 h2.1
    exact transfer (Or.inr rfl) (fun _ hj => fits_long p hw hj) check hc

end RigidityLineClauses
