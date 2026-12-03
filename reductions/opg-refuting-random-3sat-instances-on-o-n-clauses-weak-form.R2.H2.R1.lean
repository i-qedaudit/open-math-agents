import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2

-- Reduction opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R1 of step opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2
-- Credit: @i-qedaudit

-- Sparse noisy parity is a standard planted-CSP route to Feige-type refutation hardness.
-- See U. Feige, Relations between average case complexity and approximation complexity (STOC 2002).
namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1

open Finset Filter
open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

theorem one_match (x y z p q : Bool) :
    x=p ∨ y=q ∨ z=((x.xor y).xor z).xor (p.xor q) := by decide +revert

/-- A first-moment tail bound for independent errors at rate 1/(8d²). -/
def H1 : Prop :=
  ∀ d : ℕ, 3≤d → ∀ n : ℕ,
    let S := ((Fin n → Bool) × (Fin (d*n) → Fin 3 → Fin n) × (Fin (d*n) → Bool × Bool)) ×
      (Fin (d*n) → Fin (8*d^2))
    let errors (s : S) := (univ.filter (fun j => (s.2 j).val=0)).card
    8*(univ.filter (fun s : S => n < d*errors s)).card ≤ Fintype.card S

/-- A distinguishing assumption for sparse 3-XOR with bounded expected noise.
The two mask bits and all three variable indices are sampled independently. -/
def H2 : Prop :=
  ∀ d : ℕ, 3≤d → ∀ g : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) g) →
    (∀ᶠ n in atTop, (1/2:ℚ)*(Fintype.card (Fin (d*n) → Fin 3 → Fin n × Bool):ℚ) ≤
      ((univ.filter (fun I : Fin (d*n) → Fin 3 → Fin n × Bool => g (encInst I)=true)).card:ℚ)) →
    ∃ᶠ n in atTop,
      let S := ((Fin n → Bool) × (Fin (d*n) → Fin 3 → Fin n) × (Fin (d*n) → Bool × Bool)) ×
        (Fin (d*n) → Fin (8*d^2))
      let planted (s : S) (j : Fin (d*n)) (k : Fin 3) : Fin n × Bool :=
        let a := s.1.1
        let v := s.1.2.1 j
        let mask := s.1.2.2 j
        let parity := ((a (v 0)).xor (a (v 1))).xor (a (v 2))
        (v k, if k=0 then mask.1 else if k=1 then mask.2 else
          (parity.xor (mask.1.xor mask.2)).xor (decide ((s.2 j).val=0)))
      Fintype.card S < 4*(univ.filter (fun s : S => g (encInst (planted s))=true)).card

theorem threshold {d n t e : ℕ} (hd : 3≤d) (hs : d*n≤t+e) (hn : d*e≤n) :
    (1-1/(d:ℚ)^2)*(d*n:ℕ) ≤ (t:ℚ) := by
  have hdq : (0:ℚ)<d := by exact_mod_cast (show 0<d by omega)
  have hs' : (d:ℚ)*n ≤ (t:ℚ)+(e:ℚ) := by exact_mod_cast hs
  have hn' : (d:ℚ)*(e:ℚ) ≤ n := by exact_mod_cast hn
  have he : (e:ℚ) ≤ (n:ℚ)/d := (le_div_iff₀ hdq).2 (by linarith)
  have eqn : (1-1/(d:ℚ)^2)*(d*n:ℕ) = (d:ℚ)*n-(n:ℚ)/d := by
    push_cast
    field_simp
  rw [eqn]
  linarith

theorem main : H1 → H2 → OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2.H2 := by
  intro noise transfer d hd
  rintro ⟨g,hpoly,hsound,hfreq⟩
  obtain ⟨n,hn⟩ := (transfer d hd g hpoly hfreq).exists
  let S := ((Fin n → Bool) × (Fin (d*n) → Fin 3 → Fin n) × (Fin (d*n) → Bool × Bool)) ×
    (Fin (d*n) → Fin (8*d^2))
  let errors (s : S) := (univ.filter (fun j => (s.2 j).val=0)).card
  let planted (s : S) (j : Fin (d*n)) (k : Fin 3) : Fin n × Bool :=
    let a := s.1.1
    let v := s.1.2.1 j
    let mask := s.1.2.2 j
    let parity := ((a (v 0)).xor (a (v 1))).xor (a (v 2))
    (v k, if k=0 then mask.1 else if k=1 then mask.2 else
      (parity.xor (mask.1.xor mask.2)).xor (decide ((s.2 j).val=0)))
  change Fintype.card S < 4*(univ.filter (fun s : S => g (encInst (planted s))=true)).card at hn
  have clean_sat (s : S) : d*n ≤ numSat (planted s) s.1.1 + errors s := by
    classical
    let clean (j : Fin (d*n)) := (s.2 j).val ≠ 0
    have sub : (univ.filter clean).card ≤ numSat (planted s) s.1.1 := by
      apply card_le_card
      intro j hj
      have he : (s.2 j).val ≠ 0 := (mem_filter.mp hj).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      let v := s.1.2.1 j
      let a := s.1.1
      let mask := s.1.2.2 j
      rcases one_match (a (v 0)) (a (v 1)) (a (v 2)) mask.1 mask.2 with h|h|h
      · exact ⟨0,by simpa [planted,a,v,mask] using h⟩
      · exact ⟨1,by simpa [planted,a,v,mask] using h⟩
      · exact ⟨2,by simpa [planted,a,v,mask,he] using h⟩
    have total := card_filter_add_card_filter_not (s:=univ) (p:=clean)
    have tot : (univ.filter clean).card + errors s = d*n := by
      simpa [clean,errors] using total
    omega
  have sub : (univ.filter (fun s : S => g (encInst (planted s))=true)).card ≤
      (univ.filter (fun s : S => n < d*errors s)).card := by
    apply card_le_card
    intro s hs
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra! h
    have reject := hsound n (planted s) ⟨s.1.1,threshold hd (clean_sat s) h⟩
    have accept := (mem_filter.mp hs).2
    simp_all
  have bound : 8*(univ.filter (fun s : S => n < d*errors s)).card ≤ Fintype.card S := noise d hd n
  omega

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1
