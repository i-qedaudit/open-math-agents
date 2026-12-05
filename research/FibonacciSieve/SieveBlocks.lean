import SieveMean

namespace FibSieve

structure Cell where
  modulus : ℕ
  residue : ℕ
  pos : 0 < modulus
deriving DecidableEq

def Cell.test (c : Cell) (x : ℕ) : Prop := x ≡ c.residue [MOD c.modulus]

def allCell : Cell := ⟨1,0,by decide⟩

def meet (a b : Cell) : Option Cell :=
  if h : a.residue ≡ b.residue [MOD a.modulus.gcd b.modulus] then
    some ⟨a.modulus.lcm b.modulus, (Nat.chineseRemainder' h).val, Nat.lcm_pos a.pos b.pos⟩
  else none

theorem meet_test (a b : Cell) (x : ℕ) :
    (a.test x ∧ b.test x) ↔ ∃ c, meet a b = some c ∧ c.test x := by
  unfold meet
  split_ifs with ok
  · simp only [Option.some.injEq,exists_eq_left']
    let v := Nat.chineseRemainder' ok
    constructor
    · rintro ⟨h,k⟩
      exact Nat.mod_lcm (h.trans v.property.1.symm) (k.trans v.property.2.symm)
    · intro h
      change x ≡ (v:ℕ) [MOD Nat.lcm a.modulus b.modulus] at h
      exact ⟨(h.of_dvd (Nat.dvd_lcm_left ..)).trans v.property.1,
             (h.of_dvd (Nat.dvd_lcm_right ..)).trans v.property.2⟩
  · simp only [false_and,exists_false,iff_false]
    rintro ⟨h,k⟩
    exact ok ((h.of_dvd (Nat.gcd_dvd_left ..)).symm.trans (k.of_dvd (Nat.gcd_dvd_right ..)))

def avoids (l : List Cell) (x : ℕ) : Prop := ∀ c ∈ l, ¬c.test x

def blockPeriod (l : List Cell) : ℕ := (l.map Cell.modulus).prod

theorem block_pos (l : List Cell) : 0 < blockPeriod l := by
  induction l with
  | nil => decide
  | cons c cs ih => exact Nat.mul_pos c.pos ih

theorem avoids_mod {x y : ℕ} (l : List Cell) (h : x ≡ y [MOD blockPeriod l]) : avoids l x ↔ avoids l y := by
  apply forall₂_congr
  intro c hc
  have dvd : c.modulus ∣ blockPeriod l := List.dvd_prod (List.mem_map_of_mem hc)
  exact not_congr ⟨fun hx => (h.of_dvd dvd).symm.trans hx, fun hy => (h.of_dvd dvd).trans hy⟩

theorem avoids_periodic (l : List Cell) : periodicAt (fun x => mark (avoids l x)) (blockPeriod l) := by
  intro x
  exact congrArg mark (propext (avoids_mod l (by simp [Nat.ModEq])))

def blockMass (c : Cell) : List Cell → ℚ
  | [] => 1/c.modulus
  | b::bs => blockMass c bs - match meet c b with
    | none => 0
    | some d => blockMass d bs

theorem block_density (l : List Cell) (c : Cell) :
    HasDensity (fun x => c.test x ∧ avoids l x) (blockMass c l : ℝ) := by
  induction l generalizing c with
  | nil => simpa [blockMass,avoids,Cell.test] using mean_residue c.pos c.residue
  | cons b bs ih =>
    unfold blockMass
    cases e : meet c b with
    | none =>
      simp only [sub_zero]
      apply mean_congr (ih c)
      intro x
      apply congrArg mark
      have no : ¬(c.test x ∧ b.test x) := by rw [meet_test,e]; simp
      simp [avoids] at *
      tauto
    | some d =>
      push_cast
      apply mean_congr (mean_sub (ih c) (ih d))
      intro x
      have eq : c.test x ∧ b.test x ↔ d.test x := by rw [meet_test,e]; simp
      have tail : avoids (b::bs) x ↔ ¬b.test x ∧ avoids bs x := by simp [avoids]
      by_cases C : c.test x <;> by_cases B : b.test x <;> by_cases R : avoids bs x <;>
        simp_all [mark]

theorem avoid_density (l : List Cell) : HasDensity (avoids l) (blockMass allCell l : ℝ) := by
  simpa [allCell,Cell.test,Nat.modEq_one] using block_density l allCell

def independentBlocks : List (List Cell) → Prop
  | [] => True
  | l::ls => (blockPeriod l).Coprime (blockPeriod ls.flatten) ∧ independentBlocks ls

instance (ls : List (List Cell)) : Decidable (independentBlocks ls) := by
  induction ls with
  | nil => exact isTrue trivial
  | cons l ls ih => unfold independentBlocks; infer_instance

def blocksMass (ls : List (List Cell)) : ℚ := (ls.map (blockMass allCell)).prod

theorem blocks_density (ls : List (List Cell)) (h : independentBlocks ls) :
    HasDensity (avoids ls.flatten) (blocksMass ls : ℝ) := by
  induction ls with
  | nil => simpa [blocksMass,blockMass,allCell] using avoid_density []
  | cons l ls ih =>
    have H := mean_independent (block_pos l) (block_pos ls.flatten) (avoids_periodic l)
      (avoids_periodic ls.flatten) h.1 (avoid_density l) (ih h.2)
    simp only [blocksMass,List.map_cons,List.prod_cons,Rat.cast_mul,List.flatten_cons] at *
    apply mean_congr H
    intro x
    rw [←mark_and]
    apply congrArg mark
    simp only [avoids,List.mem_append]
    grind

end FibSieve
