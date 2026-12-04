import KaprekarBandRealization
import OddFixedConsequences

/-! The exceptional two-digit integer and the two infinite families of special fixed points. -/
namespace ElevenSpecialNumbers
open KaprekarDigits KaprekarNatural NinePairs NestedKaprekarBands KaprekarFixedBalance
open KaprekarBandRealization OddFixedFrame OddFixedConsequences

inductive Index where
  | two
  | four (k : ℕ)
  | nine (u : ℕ)
deriving DecidableEq

def bandsTwo : List Band := [⟨3,7,1⟩]
def bandsFour (k : ℕ) : List Band := [⟨1,8,1⟩,⟨2,8,k⟩,⟨3,7,1⟩,⟨4,7,1⟩,⟨4,6,k+1⟩]
def bandsNine (t : ℕ) : List Band := [⟨1,10,t⟩,⟨2,9,t⟩,⟨3,8,t⟩,⟨5,7,t⟩]

def inputWord : Index → List ℤ
  | .two => source 3 0 bandsTwo
  | .four k => source 4 0 (bandsFour k)
  | .nine u => source 5 (u+1) (bandsNine (u+1))

def point (i : Index) := KaprekarBandRealization.number 11 (inputWord i)
def width : Index → ℕ
  | .two => 2
  | .four k => 8+4*k
  | .nine u => 9*(u+1)

theorem properties (i : Index) : (digits 11 (point i)).Perm (inputWord i) ∧
    step 11 (point i)=point i ∧
    ∀ n, (digits 11 n).Perm (inputWord i) → step 11 n=n → n=point i := by
  cases i with
  | two =>
    apply balanced (by decide) bandsTwo 3 0 (a:=4) (d:=4)
    · norm_num [nested,bandsTwo]
    · decide
    · decide
    · intro f
      norm_num [totalLoss,bandsTwo,loss,edge,gap]
      ring
  | four k =>
    apply balanced (by decide) (bandsFour k) 4 0 (a:=7) (d:=2)
    · norm_num [nested,bandsFour]
    · simp [bandsFour,gaps]
    · simp only [bandsFour,gaps,List.getLast?_append,List.getLast?_replicate]
      simp
    · intro f
      norm_num [totalLoss,bandsFour,loss,edge,gap]
      ring
  | nine u =>
    apply balanced (by decide) (bandsNine (u+1)) 5 (u+1) (a:=9) (d:=2)
    · norm_num [nested,bandsNine]
    · simp [bandsNine,gaps,List.head?_append,List.head?_replicate]
    · simp [bandsNine,gaps,List.getLast?_append,List.getLast?_replicate]
    · intro f
      norm_num [totalLoss,bandsNine,loss,edge,gap]
      ring

theorem digit_length (i : Index) : (Nat.digits 11 (point i)).length=width i := by
  have h := (properties i).1.length_eq
  simp only [digits,List.length_map] at h
  rw [h]
  cases i <;> simp [width,inputWord,bandsTwo,bandsFour,bandsNine,source] <;> omega

theorem positive (i : Index) : 0 < point i := by
  have h := digit_length i
  by_contra! no
  have eq : point i=0 := by omega
  rw [eq] at h
  cases i <;> simp [width] at h
  all_goals omega

theorem zero_count (i : Index) : (digits 11 (point i)).count 0=0 := by
  rw [List.perm_iff_count.mp (properties i).1 0]
  cases i <;> simp [inputWord,bandsTwo,bandsFour,bandsNine,source,List.count_replicate]

theorem special (i : Index) : ¬regular 10 (point i) := by
  intro reg
  have h := reg.1 0 (by decide) (by decide)
  have h' : 0 < (digits 11 (point i)).count 0 := by simpa [hist,LiftBags.bag,Multiset.coe_count] using h
  rw [zero_count] at h'
  omega

theorem top_count (i : Index) : (digits 11 (point i)).count 10=
    (match i with | .nine u => u+1 | _ => 0) := by
  rw [List.perm_iff_count.mp (properties i).1 10]
  cases i <;> simp [inputWord,bandsTwo,bandsFour,bandsNine,source,List.count_replicate]

theorem injective : Function.Injective point := by
  intro i j eq
  have wid : width i=width j := (digit_length i).symm.trans (eq ▸ digit_length j)
  have top := (top_count i).symm.trans (eq ▸ top_count j)
  clear eq
  cases i <;> cases j <;> simp only [width] at wid top
  all_goals first | rfl | (congr 1; omega)

theorem examples : point .two=40 ∧
    Nat.digits 11 (point (.four 0))=[4,6,7,8,1,3,4,7] ∧
    Nat.digits 11 (point (.nine 0))=[2,3,5,8,10,1,5,7,9] := by decide +kernel

end ElevenSpecialNumbers
