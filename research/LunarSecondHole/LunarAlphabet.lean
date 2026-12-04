import LunarTokens
import LunarKernels

/-! Prefix uniqueness and the weight polynomials of the two alphabets. -/
namespace LunarAlphabet
open LunarTokens LunarKernels LunarRenewal Finset

theorem nonempty_token {e m : ℕ} {s : List ℕ} (h : token e m s) : s ≠ [] := by
  rcases h with ⟨g,_,_,rfl⟩|⟨g,t,_,_,_,_,rfl⟩ <;> simp

theorem split_token {e m : ℕ} {a b x y : List ℕ} (ha : token e m a) (hb : token e m b)
    (eq : a++x=b++y) : a=b ∧ x=y := by
  rcases ha with ⟨g,_,small,rfl⟩|⟨g,s,_,long,_,hs,rfl⟩ <;>
    rcases hb with ⟨k,_,small',rfl⟩|⟨k,t,_,long',_,ht,rfl⟩ <;>
    simp only [List.cons_append,List.nil_append,List.cons.injEq] at eq <;>
    obtain ⟨rfl,eq⟩ := eq
  · exact ⟨rfl,eq⟩
  · omega
  · omega
  · rcases hs with ⟨_,rfl|rfl⟩|⟨_,⟨_,rfl⟩|rfl⟩ <;>
      rcases ht with ⟨_,rfl|rfl⟩|⟨_,⟨_,rfl⟩|rfl⟩ <;> simp_all

theorem unique_parse {e m : ℕ} {a b : List (List ℕ)} (ha : ∀ s∈a,token e m s)
    (hb : ∀ s∈b,token e m s) (eq : a.flatten=b.flatten) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons t b =>
      have h := nonempty_token (hb t (by simp))
      simp_all
  | cons s a ih =>
    have h := ha s (by simp)
    cases b with
    | nil =>
      have n := nonempty_token h
      simp_all
    | cons t b =>
      obtain ⟨rfl,tail⟩ := split_token h (hb t (by simp)) eq
      exact congrArg (s::·) (ih (fun w hw => ha w (List.mem_cons_of_mem _ hw))
        (fun w hw => hb w (List.mem_cons_of_mem _ hw)) tail)

def extras (single : Bool) (d : ℕ) : List (List ℕ) :=
  if single then [[d,1],[d,2],[d+1,1],[d+1,2],[d+2,1],[d+2,2]]
  else [[d,2],[d,1,1],[d+1,1,1],[d+2,1,1]]

def alphabet (single : Bool) (d : ℕ) :=
  ((List.range (d-1)).map (fun i => [i+1])) ++ extras single d

def mode (single : Bool) : ℕ := if single then 1 else 0
def kind (single : Bool) : Kind := if single then .singleHead else .doubleHead

theorem alphabet_iff (single : Bool) {d : ℕ} (hd : 3 ≤ d) (w : List ℕ) :
    w∈alphabet single d ↔ token (mode single) (d+1) w := by
  have small : w∈(List.range (d-1)).map (fun i => [i+1]) ↔
      ∃ g, 0<g ∧ g+2≤d+1 ∧ w=[g] := by
    simp only [List.mem_map,List.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨i+1,by omega,by omega,rfl⟩
    · rintro ⟨g,pg,upper,rfl⟩
      exact ⟨g-1,by omega,by rw [Nat.sub_add_cancel (by omega : 1 ≤ g)]⟩
  rw [alphabet,List.mem_append,small,token]
  apply or_congr_right
  cases single <;> simp only [extras,mode,Bool.false_eq_true,if_false,if_true,
    List.mem_cons,List.mem_nil_iff,or_false]
  · constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨d,[2],by omega,by omega,by omega,Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩
      · exact ⟨d,[1,1],by omega,by omega,by omega,Or.inr ⟨rfl,Or.inr rfl⟩,rfl⟩
      · exact ⟨d+1,[1,1],by omega,by omega,by omega,Or.inr ⟨rfl,Or.inr rfl⟩,rfl⟩
      · exact ⟨d+2,[1,1],by omega,by omega,by omega,Or.inr ⟨rfl,Or.inr rfl⟩,rfl⟩
    · rintro ⟨g,s,_,lo,hi,(⟨he,_⟩|⟨_,⟨eq,rfl⟩|rfl⟩),rfl⟩
      · omega
      · left; congr 1; omega
      · rcases (show g=d ∨ g=d+1 ∨ g=d+2 by omega) with rfl|rfl|rfl <;> simp
  · constructor
    · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
      all_goals refine ⟨_,_,by omega,by omega,by omega,Or.inl ⟨rfl,?_⟩,rfl⟩
      all_goals first | exact Or.inl rfl | exact Or.inr rfl
    · rintro ⟨g,s,_,lo,hi,(⟨_,rfl|rfl⟩|⟨he,_⟩),rfl⟩
      all_goals first | omega | (rcases (show g=d ∨ g=d+1 ∨ g=d+2 by omega) with rfl|rfl|rfl <;> simp)

def weights {R : Type*} [CommRing R] (a : List (List ℕ)) (z : R) := (a.map (fun w => z^w.sum)).sum

theorem weight_formula {R : Type*} [CommRing R] (single : Bool) (d : ℕ) (z : R) :
    weights (alphabet single d) z=steps (kind single) d z := by
  have short (n : ℕ) : (((List.range n).map (fun i => z^(i+1))).sum)=z*(∑ i∈range n,z^i) := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,sum_range_succ,ih]; simp [pow_succ,mul_add,mul_comm]
  simp only [weights,alphabet,List.map_append,List.sum_append,List.map_map,Function.comp_def,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [short]
  cases single <;> simp [extras,kind,steps,extra,pow_succ] <;> ring

end LunarAlphabet
