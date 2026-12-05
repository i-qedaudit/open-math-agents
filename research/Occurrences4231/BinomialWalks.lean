import MarkedWords

/-! The free endpoint class is counted by Pascal's recursion. Composing
with the path bijection gives the exact histogram of common arc counts. -/

namespace BinomialWalks
open WalkCode Finset

def consEmb (b : Bool) : Word ↪ Word := ⟨List.cons b,by intro x y h; simpa using h⟩

@[simp] theorem consEmb_apply (b : Bool) (w : Word) : consEmb b w=b::w := rfl

def words : ℕ → ℕ → Finset Word
  | 0,k => if k=0 then {[]} else ∅
  | n+1,0 => (words n 0).map (consEmb true)
  | n+1,k+1 => (words n (k+1)).map (consEmb true) ∪ (words n k).map (consEmb false)

theorem map_disjoint (a b : Finset Word) :
    Disjoint (a.map (consEmb true)) (b.map (consEmb false)) := by
  rw [disjoint_left]
  intro w ha hb
  obtain ⟨u,_,rfl⟩ := mem_map.mp ha
  obtain ⟨v,_,hv⟩ := mem_map.mp hb
  simp at hv

theorem card_words (n k : ℕ) : (words n k).card=n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [words]
  | succ n ih =>
    cases k with
    | zero => simp [words,ih]
    | succ k =>
      rw [words,card_union_of_disjoint (map_disjoint ..),card_map,card_map,ih,ih,Nat.choose_succ_succ]
      exact Nat.add_comm _ _

theorem words_mem (n k : ℕ) (w : Word) : w∈words n k ↔ w.length=n ∧ w.count false=k := by
  induction n generalizing k w with
  | zero => cases k <;> cases w <;> simp [words]
  | succ n ih =>
    cases k <;> cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih]

theorem histogram (m r : ℕ) (hr : r ≤ m) :
    Nat.card (MarkedWords.markedPaths m r) = (2*m+2).choose (m-r) := by
  let e : FreeEndpoint.endpoint m r ≃ ↥(words (2*m+2) (m-r)) :=
    { toFun := fun w => ⟨w.val,(words_mem _ _ _).mpr w.property⟩
      invFun := fun w => ⟨w.val,(words_mem _ _ _).mp w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr ((MarkedWords.bijection m r hr).trans e),Nat.card_eq_fintype_card,
    Fintype.card_coe,card_words]

def shared (t : MarkedWords.Triple) := (net t.before-(t.middle.count false:ℤ)).toNat

def pathsWithCount (m r : ℕ) := { t : MarkedWords.Triple //
  Meanders.walk 0 (MarkedWords.whole t)=some 0 ∧ shared t=r ∧ MarkedWords.size t=2*m+2 }

theorem shared_positive {t : MarkedWords.Triple} {r : ℕ} (h : 0 < r) :
    shared t=r ↔ net t.before-(t.middle.count false:ℤ)=(r:ℤ) := by
  unfold shared; omega

def positiveEquiv (m r : ℕ) (hr : 0 < r) : pathsWithCount m r ≃ MarkedWords.markedPaths m r where
  toFun v := ⟨v.val,⟨v.property.1,(shared_positive hr).mp v.property.2.1⟩,v.property.2.2⟩
  invFun v := ⟨v.val,v.property.1.1,(shared_positive hr).mpr v.property.1.2,v.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem shared_bound {m r : ℕ} (v : MarkedWords.markedPaths m r) : r ≤ m := by
  let z := MarkedWords.encoding m r v
  obtain ⟨hl,hr⟩ := z.property.1
  have hs := z.property.2
  unfold MarkSplit.span at hs
  omega

theorem positive_histogram (m r : ℕ) (hr : 0 < r) :
    Nat.card (pathsWithCount m r) =
      if r ≤ m then (2*m+2).choose (m-r) else 0 := by
  rw [Nat.card_congr (positiveEquiv m r hr)]
  split_ifs with h
  · exact histogram m r h
  · let : IsEmpty (MarkedWords.markedPaths m r) := ⟨fun v => h (shared_bound v)⟩
    simp

end BinomialWalks
