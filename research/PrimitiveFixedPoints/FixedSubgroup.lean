import FixedTransport

/-! The nonzero multiples of a divisor with odd quotient are invariant under negation and doubling. -/
namespace FixedSubgroup
open LiftCore LiftBags LiftFamily FixedTransport

def multiples (a t : ℕ) := (interior t).map (fun j => (a:ℤ)*j)

theorem multiples_mem {a t : ℕ} (ht : 0 < t) (d : ℤ) :
    d ∈ multiples a t ↔ ∃ j : ℤ, (1≤j ∧ j<t) ∧ (a:ℤ)*j=d := by
  simp only [multiples,Multiset.mem_map]
  exact exists_congr (fun j => and_congr_left (fun _ => lower_mem ht j))

theorem multiples_le {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    multiples a t ≤ interior (a*t) := by
  have nd : (interior t).Nodup := Multiset.coe_nodup.mpr ((labels_order 1 (t-1)).imp (fun h => ne_of_lt h))
  have dn : (multiples a t).Nodup := nd.map (fun x y h => mul_left_cancel₀ (by exact_mod_cast ha.ne') h)
  apply (Multiset.le_iff_subset dn).mpr
  intro d hd
  obtain ⟨j,⟨jl,jh⟩,rfl⟩ := (multiples_mem ht _).mp hd
  apply (lower_mem (Nat.mul_pos ha ht) _).mpr
  push_cast
  constructor
  · have h : (0:ℤ)<a*j := mul_pos (by omega) (by omega); omega
  · exact mul_lt_mul_of_pos_left jh (by omega)

theorem multiples_card (a t : ℕ) : (multiples a t).card=t-1 := by simp [multiples,lower]

private theorem move_all {t : ℕ} (ht : 0 < t) (odd : Odd t) :
    (full t).map (move t)=full t := by
  obtain ⟨m,form⟩ := odd
  have cast : (t:ℤ)=2*(m:ℤ)+1 := by exact_mod_cast form
  have inv (x : ℤ) : (m:ℤ)*(-2*x) ≡ x [ZMOD t] :=
    Int.modEq_iff_dvd.mpr ⟨x,by rw [cast]; ring⟩
  have nd : (full t).Nodup := Multiset.coe_nodup.mpr ((labels_order 1 t).imp (fun h => ne_of_lt h))
  have mapped : ((full t).map (move t)).Nodup := by
    refine Multiset.Nodup.map_on ?_ nd
    intro x hx y hy eq
    have xa := labels_mem.mp hx
    have ya := labels_mem.mp hy
    change rep t (-2*x)=rep t (-2*y) at eq
    have xy : -2*x ≡ -2*y [ZMOD t] := (rep_mod t _).symm.trans (eq ▸ rep_mod t _)
    have h := (inv x).symm.trans ((xy.mul_left m).trans (inv y))
    exact (rep_same (by omega : 1≤x ∧ x≤(t:ℤ))).symm.trans ((rep_congr h).trans (rep_same (by omega)))
  apply Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset mapped).mpr ?_) (by simp)
  intro y hy
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hy
  have := rep_bound (B:=(t:ℤ)) (by omega) (-2*j)
  change move t j ∈ labels 1 t
  apply labels_mem.mpr
  dsimp [move]
  omega

private theorem move_interior {t : ℕ} (ht : 0 < t) (odd : Odd t) :
    (interior t).map (move t)=interior t := by
  have all := move_all ht odd
  have top : move t (t:ℤ)=t := (rep_congr (Int.modEq_iff_dvd.mpr ⟨2,by ring⟩)).trans (rep_zero (by omega))
  have eq : full t=interior t+{(t:ℤ)} := by rw [full,lower_end ht,bag_append]; rfl
  rw [eq,Multiset.map_add,Multiset.map_singleton,top] at all
  exact add_right_cancel all

private theorem scale_rep {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (x : ℤ) :
    rep (a*t:ℕ) ((a:ℤ)*x)=(a:ℤ)*rep t x := by
  have h : (a:ℤ)*x ≡ a*rep t x [ZMOD (a:ℤ)*t] := (rep_mod t x).symm.mul_left'
  have bound := rep_bound (B:=(t:ℤ)) (by omega) x
  push_cast
  refine (rep_congr h).trans (rep_same ⟨?_,?_⟩)
  · have : (0:ℤ)<a*rep t x := mul_pos (by omega) (by omega); omega
  · exact mul_le_mul_of_nonneg_left bound.2 (by omega)

private theorem scale_map {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (p : ℤ) :
    (multiples a t).map (fun d => rep (a*t:ℕ) (p*d))=
      ((interior t).map (fun d => rep t (p*d))).map (fun j => (a:ℤ)*j) := by
  rw [multiples,Multiset.map_map,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro j _
  change rep _ (p*((a:ℤ)*j))=(a:ℤ)*rep t (p*j)
  rw [show p*((a:ℤ)*j)=(a:ℤ)*(p*j) by ring,scale_rep ha ht]

theorem invariants {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (odd : Odd t) :
    symmetric (a*t) (multiples a t) ∧ (multiples a t).map (move (a*t))=multiples a t := by
  have neg := scale_map ha ht (-1)
  simp only [neg_one_mul] at neg
  have m := scale_map ha ht (-2)
  change _ = ((interior t).map (negDigit t)).map _ at neg
  change _ = ((interior t).map (move t)).map _ at m
  rw [show (interior t).map (negDigit t)=_ from interior_sym ht] at neg
  rw [move_interior ht odd] at m
  exact ⟨neg,m⟩

/-- Relative to one of each digit, replace the selected interior labels by c copies each. -/
def extras (a t c : ℕ) := (interior (a*t)-multiples a t)+c • multiples a t

theorem exchange {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (c : ℕ) :
    extras a t c+multiples a t=interior (a*t)+c • multiples a t := by
  dsimp [extras]
  rw [add_right_comm,tsub_add_cancel_of_le (multiples_le ha ht)]

theorem located {a t : ℕ} (ha : 0 < a) (ht : 0 < t) (c : ℕ) : inside (a*t) (extras a t c) := by
  intro d hd
  have h : d∈extras a t c+multiples a t := Multiset.mem_add.mpr (.inl hd)
  rw [exchange ha ht] at h
  apply (lower_mem (Nat.mul_pos ha ht) d).mp
  rcases Multiset.mem_add.mp h with h|h
  · exact h
  · exact Multiset.mem_of_le (multiples_le ha ht) (Multiset.mem_nsmul.mp h).2

end FixedSubgroup
