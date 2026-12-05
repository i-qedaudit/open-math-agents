import CycleTiles

namespace CycleExceptions

def conj (s p : Matrix2) := s.inv.mul (p.mul s)

theorem conj_unit {s : Matrix2} (hs : s.det ≠ 0) : conj s Matrix2.unit = Matrix2.unit := by
  simp [conj, Matrix2.inv_mul hs]

theorem conj_mul {s : Matrix2} (hs : s.det ≠ 0) (p q : Matrix2) :
    conj s (p.mul q) = (conj s p).mul (conj s q) := by
  unfold conj
  simp only [Matrix2.mul_assoc]
  rw [←Matrix2.mul_assoc s s.inv, Matrix2.mul_inv hs, Matrix2.unit_mul]

def initial : Vector2 := (1, 0)

def mass (v : Vector2) := |v.1|+|v.2|

def negV (v : Vector2) : Vector2 := (-v.1, -v.2)

@[simp] theorem neg_negV (v : Vector2) : negV (negV v) = v := by simp [negV]
theorem act_negV (p : Matrix2) (v : Vector2) : p.act (negV v) = negV (p.act v) := by
  apply Prod.ext <;> dsimp [negV, Matrix2.act] <;> ring
theorem act_negative (p : Matrix2) (v : Vector2) : (p.scale (-1)).act v = negV (p.act v) := by
  apply Prod.ext <;> dsimp [negV, Matrix2.act, Matrix2.scale] <;> ring

def PosMass (a : ℚ) (v : Vector2) := 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ a ≤ v.1+v.2
def Large (a : ℚ) (v : Vector2) := PosMass a v ∨ PosMass a (negV v)
theorem large_negV (a : ℚ) (v : Vector2) : Large a (negV v) ↔ Large a v := by
  simp [Large, or_comm]

theorem mass_ge {a : ℚ} {v : Vector2} (h : Large a v) : a ≤ mass v := by
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact h.trans (add_le_add (le_abs_self _) (le_abs_self _))
  · exact h.trans (add_le_add (neg_le_abs _) (neg_le_abs _))

def PosColumns (p : Matrix2) :=
  0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ 0 ≤ p.d ∧ 2 ≤ p.a+p.c ∧ 2 ≤ p.b+p.d

def Growing (p : Matrix2) := PosColumns p ∨ PosColumns (p.scale (-1))
instance (p : Matrix2) : Decidable (Growing p) := by unfold Growing PosColumns; infer_instance

theorem positive_step {a : ℚ} {p : Matrix2} {v : Vector2} (hp : PosColumns p)
    (hv : PosMass a v) : PosMass (2*a) (p.act v) := by
  rcases hp with ⟨ha, hb, hc, hd, h₁, h₂⟩
  rcases hv with ⟨hx, hy, hs⟩
  refine ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy),
    add_nonneg (mul_nonneg hc hx) (mul_nonneg hd hy),?_⟩
  dsimp [Matrix2.act]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) hx, mul_nonneg (sub_nonneg.mpr h₂) hy]

theorem large_step {a : ℚ} {p : Matrix2} {v : Vector2} (hp : Growing p) (hv : Large a v) :
    Large (2*a) (p.act v) := by
  have pos (q : Matrix2) (hq : PosColumns q) : Large (2*a) (q.act v) := by
    rcases hv with h|h
    · exact Or.inl (positive_step hq h)
    · exact Or.inr (act_negV q v ▸ positive_step hq h)
  rcases hp with h|h
  · exact pos p h
  · have := pos _ h
    rwa [act_negative, large_negV] at this

theorem blocks_grow {e : ℚ} {k : ℕ} {s : Matrix2} (hs : s.det ≠ 0)
    (hp : ∀ b, Growing (conj s (tour e (tile k b)))) (bs : List Bool)
    (a : ℚ) (v : Vector2) (hv : Large a v) :
    Large (2^bs.length*a) ((conj s (tour e (expand k bs))).act v) := by
  induction bs generalizing a v with
  | nil => simpa [expand, tour, conj_unit hs] using hv
  | cons b bs ih =>
    change Large (2^(bs.length+1)*a)
      ((conj s (tour e (tile k b++expand k bs))).act v)
    rw [tour_append, conj_mul hs, Matrix2.act_mul, pow_succ, mul_assoc]
    exact ih _ _ (large_step (hp b) hv)

theorem closed_blocks {e : ℚ} {u r : List ℕ} (he : tour e (u++r) = Matrix2.unit) :
    tour e u = (tour e r).inv := by
  rw [tour_append] at he
  calc tour e u = ((tour e r).inv.mul (tour e r)).mul (tour e u) := by
         rw [Matrix2.inv_mul (by rw [det_tour]; decide), Matrix2.unit_mul]
       _ = (tour e r).inv := by rw [Matrix2.mul_assoc, he, Matrix2.mul_unit]

theorem exclude_cone {e : ℚ} {k cap t₀ n : ℕ} {s : Matrix2} (hs : s.det ≠ 0)
    (hc : ∀ b, (tile k b).length ≤ cap)
    (hg : ∀ b, Growing (conj s (tour e (tile k b))))
    (hr : ∀ b, ∀ i : Fin (tile k b).length,
      mass ((conj s (tour e ((tile k b).take i.val)).inv).act initial) < 2^t₀)
    (hn : t₀*cap ≤ n) : tour e (fibPrefix n) ≠ Matrix2.unit := by
  intro h
  obtain ⟨bs, b, t, ht, key⟩ := prefix_decomposition k n
  have len := tile_count k cap n hc bs b t ht key
  have count : t₀ ≤ bs.length := by
    by_contra! hsmall
    exact (not_lt_of_ge (Nat.mul_le_mul_right cap hsmall) ((Nat.lt_of_le_of_lt hn len)))
  rw [key] at h
  have grow := blocks_grow hs hg bs 1 initial (Or.inl (by norm_num [PosMass, initial]))
  rw [mul_one, closed_blocks h] at grow
  have low : (2:ℚ)^t₀ ≤ 2^bs.length := pow_le_pow_right₀ (by norm_num) count
  exact (not_lt_of_ge (low.trans (mass_ge grow))) (hr b ⟨t, ht⟩)

end CycleExceptions
