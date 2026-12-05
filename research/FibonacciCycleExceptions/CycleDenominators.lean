import CycleCones

namespace CycleExceptions

/-- The vector has denominator exactly a power of two, detected by the sum of its coordinates. -/
def DenState (k : ℕ) (v : Vector2) :=
  ∃ x y : ℤ, 2^k*v.1 = (x:ℚ) ∧ 2^k*v.2 = (y:ℚ) ∧ Odd (x+y)

theorem dyadic_step (p : Matrix2) (a b c d : ℤ)
    (ha : 2*p.a = (a:ℚ)) (hb : 2*p.b = (b:ℚ)) (hc : 2*p.c = (c:ℚ)) (hd : 2*p.d = (d:ℚ))
    (h₁ : Odd (a+c)) (h₂ : Odd (b+d)) {k : ℕ} {v : Vector2} (h : DenState k v) :
    DenState (k+1) (p.act v) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  refine ⟨a*x+b*y, c*x+d*y,?_,?_,?_⟩
  · push_cast
    rw [←ha,←hb,←hx,←hy, pow_succ]
    dsimp [Matrix2.act]; ring
  · push_cast
    rw [←hc,←hd,←hx,←hy, pow_succ]
    dsimp [Matrix2.act]; ring
  · obtain ⟨u, hu⟩ := h₁
    obtain ⟨w, hw⟩ := h₂
    obtain ⟨z, hz⟩ := hxy
    refine ⟨u*x+w*y+z,?_⟩
    linear_combination x*hu+y*hw+hz

set_option maxRecDepth 4000 in
theorem unit_tiles {k : ℕ} {v : Vector2} (h : DenState k v) (b : Bool) :
    DenState (k+1) ((tour 1 (tile 7 b)).act v) := by
  cases b
  · exact dyadic_step _ 1 1 (-2) 2 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) h
  · exact dyadic_step _ (-2) 2 (-3) 1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) h

theorem denominators_grow (bs : List Bool) (k : ℕ) (v : Vector2) (h : DenState k v) :
    DenState (k+bs.length) ((tour 1 (expand 7 bs)).act v) := by
  induction bs generalizing k v with
  | nil => simpa [expand, tour] using h
  | cons b tail ih =>
    change DenState (k+(tail.length+1)) ((tour 1 (tile 7 b++expand 7 tail)).act v)
    rw [tour_append, Matrix2.act_mul, show k+(tail.length+1) = (k+1)+tail.length by omega]
    exact ih _ _ (unit_tiles h b)

def residualSum (b : Bool) (i : Fin (tile 7 b).length) : ℚ :=
  let v := (tour 1 ((tile 7 b).take i.val)).inv.act initial
  4*(v.1+v.2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem residual_integer : ∀ b (i : Fin (tile 7 b).length),
    residualSum b i = ((residualSum b i).num:ℚ) := by decide +kernel

theorem exclude_one {n : ℕ} (hn : 165 ≤ n) : tour 1 (fibPrefix n) ≠ Matrix2.unit := by
  intro h
  obtain ⟨bs, b, t, ht, key⟩ := prefix_decomposition 7 n
  have size := tile_count 7 55 n (by decide) bs b t ht key
  have h₃ : 3 ≤ bs.length := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h₃
  let v := (tour 1 ((tile 7 b).take t)).inv.act initial
  have den := denominators_grow bs 0 initial ⟨1, 0, by norm_num [initial], by norm_num [initial], by decide⟩
  rw [key] at h
  rw [Nat.zero_add, closed_blocks h] at den
  obtain ⟨x, y, hx, hy, ho⟩ := den
  let z := (residualSum b ⟨t, ht⟩).num
  have hz : 4*(v.1+v.2) = (z:ℚ) := residual_integer b ⟨t, ht⟩
  change 2^bs.length*v.1 = (x:ℚ) at hx
  change 2^bs.length*v.2 = (y:ℚ) at hy
  have qeq : ((x+y:ℤ):ℚ) = 2*((2:ℚ)^m*(z:ℚ)) := by
    push_cast
    rw [←hx,←hy,←mul_add, hm, pow_add,←hz]
    ring
  have zeq : x+y = 2*((2:ℤ)^m*z) := by exact_mod_cast qeq
  obtain ⟨w, hw⟩ := ho
  omega

end CycleExceptions
