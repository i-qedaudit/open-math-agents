import NineArithmeticStep

/-! Even-mass recurrent candidates, indexed by five-part compositions of the half-mass. -/
namespace NineEvenCandidates
open NineWidthCore NineArithmeticStep

def evenRow (r : Row) := r.a%2=0 ∧ r.b%2=0 ∧ r.c%2=0 ∧ r.mid%2=0 ∧ r.top%2=0
instance (r : Row) : Decidable (evenRow r) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def clears : ℕ → Row → Bool
  | 0, r => decide (evenRow r)
  | k+1, r => if evenRow r then true else
      match edge r with
      | none => true
      | some y => clears k y

def rows (N a b : ℕ) : List Row := do
  let c ← List.range' 1 (N-a-b-2)
  let d ← List.range' 1 (N-a-b-c-1)
  pure ⟨a,b,c,2*d,2*(N-a-b-c-d)⟩

theorem member {r : Row} (pos : positive r) (evenMid : r.mid%2=0) (evenTop : r.top%2=0) :
    let N := mass r/2
    r∈rows N r.a r.b ∧ 1≤r.a ∧ r.a≤N-4 ∧ 1≤r.b ∧ r.b≤N-r.a-3 := by
  rcases r with ⟨a,b,c,d,t⟩
  rcases pos with ⟨ha,hb,hc,hd,ht⟩
  dsimp [mass,rows] at *
  simp only [List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,List.mem_range'_1]
  constructor
  · refine ⟨c,⟨by omega,by omega⟩,d/2,⟨by omega,by omega⟩,?_⟩
    congr 1 <;> omega
  · omega

def band (N a start count : ℕ) := (List.range' start count).all (fun b => (rows N a b).all (clears 6))

theorem from_band {N a b start count : ℕ} (cert : band N a start count=true)
    (lo : start≤b) (hi : b<start+count) : (rows N a b).all (clears 6)=true := by
  apply List.all_eq_true.mp cert b
  exact List.mem_range'_1.mpr ⟨lo,hi⟩

end NineEvenCandidates
