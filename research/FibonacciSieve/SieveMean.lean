import Mathlib

namespace FibSieve

open Filter Finset
open scoped Topology BigOperators

noncomputable def mark (P : Prop) : ℝ := open Classical in if P then 1 else 0
noncomputable def average (f : ℕ → ℝ) : ℕ → ℝ := fun N => (∑ x ∈ range N, f x) / N
def HasMean (f : ℕ → ℝ) (v : ℝ) : Prop := Tendsto (average f) atTop (𝓝 v)
def HasDensity (P : ℕ → Prop) (v : ℝ) : Prop := HasMean (fun x => mark (P x)) v
def periodicAt (f : ℕ → ℝ) (m : ℕ) : Prop := ∀ x, f (x % m) = f x

theorem mean_congr {f g : ℕ → ℝ} {v : ℝ} (h : HasMean f v) (e : ∀ x, f x = g x) : HasMean g v :=
  (funext e) ▸ h

theorem mean_zero : HasMean (fun _ => 0) 0 := by
  unfold HasMean average
  simpa only [sum_const_zero,zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

theorem mean_sub {f g : ℕ → ℝ} {u v : ℝ} (h : HasMean f u) (k : HasMean g v) :
    HasMean (fun x => f x - g x) (u-v) := by
  unfold HasMean average at h k ⊢
  simpa only [sum_sub_distrib,sub_div] using h.sub k

theorem mean_scale (a : ℝ) {f : ℕ → ℝ} {v : ℝ} (h : HasMean f v) :
    HasMean (fun x => a*f x) (a*v) := by
  unfold HasMean average at h ⊢
  simpa only [←mul_sum,mul_div_assoc] using h.const_mul a

theorem mean_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (w : ι → ℝ)
    (h : ∀ i ∈ s, HasMean (f i) (w i)) :
    HasMean (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, w i) := by
  have eq : average (fun x => ∑ i ∈ s, f i x) = fun N => ∑ i ∈ s, average (f i) N := by
    funext N
    simp only [average, ←Finset.sum_div]
    rw [sum_comm]
  rw [HasMean,eq]
  exact tendsto_finsetSum _ h

theorem count_mark (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ∑ x ∈ range N, mark (P x) = (Nat.count P N : ℝ) := by
  rw [Nat.count_eq_card_filter_range,←Finset.sum_boole (R:=ℝ)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [mark,h]

theorem mean_residue {m : ℕ} (hm : 0 < m) (r : ℕ) :
    HasDensity (fun x => x ≡ r [MOD m]) (1/(m:ℝ)) := by
  rw [HasDensity,HasMean,←tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have pos : 0 < (m:ℝ) := by positivity
  have npos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  simp only [average,count_mark,Nat.count_modEq_card N hm r,Real.norm_eq_abs]
  have eq : (N%m:ℕ) + (m:ℝ) * (N/m : ℕ) = N := by exact_mod_cast Nat.mod_add_div N m
  have remL : (0:ℝ) ≤ (N%m:ℕ) := by positivity
  have remU : ((N%m:ℕ):ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> field_simp <;> nlinarith

theorem mark_and (p q : Prop) : mark (p ∧ q) = mark p * mark q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [mark,hp,hq]

theorem residue_expansion {m : ℕ} (hm : 0 < m) {f : ℕ → ℝ} (hp : periodicAt f m) (x : ℕ) :
    ∑ r ∈ range m, f r * mark (x ≡ r [MOD m]) = f x := by
  classical
  rw [Finset.sum_eq_single_of_mem (x%m) (mem_range.mpr (Nat.mod_lt _ hm))]
  · simpa [mark,Nat.ModEq] using hp x
  · intro r hr nr
    have lt := mem_range.mp hr
    have ne : ¬ x ≡ r [MOD m] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt lt,eq_comm] using nr
    simp [mark,ne]

theorem mean_residue_pair {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n) (a b : ℕ) :
    HasMean (fun x => mark (x ≡ a [MOD m]) * mark (x ≡ b [MOD n])) (1/((m:ℝ)*n)) := by
  let v := Nat.chineseRemainder co a b
  have base := mean_residue (Nat.mul_pos hm hn) (v : ℕ)
  push_cast at base
  apply mean_congr base
  intro x
  rw [←mark_and]
  apply congrArg mark
  apply propext
  exact ⟨fun h => ⟨(h.of_dvd (dvd_mul_right _ _)).trans v.property.1,
    (h.of_dvd (dvd_mul_left _ _)).trans v.property.2⟩,
    fun h => Nat.chineseRemainder_modEq_unique co h.1 h.2⟩

theorem mean_periodic_residue {f : ℕ → ℝ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hf : periodicAt f m) (co : m.Coprime n) (b : ℕ) :
    HasMean (fun x => f x * mark (x ≡ b [MOD n])) (average f m / n) := by
  have h := mean_sum (range m) _ _ (fun a _ => mean_scale (f a) (mean_residue_pair hm hn co a b))
  have mass : (∑ a ∈ range m, f a * (1/((m:ℝ)*n))) = average f m / n := by
    rw [← Finset.sum_mul]
    simp only [average, div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  rw [mass] at h
  apply mean_congr h
  intro x
  simp only [←mul_assoc,←sum_mul,residue_expansion hm hf]

theorem mean_periodic {f : ℕ → ℝ} {m : ℕ} (hm : 0 < m) (hf : periodicAt f m) : HasMean f (average f m) := by
  simpa [mark,Nat.modEq_one] using mean_periodic_residue hm (by decide : 0<1) hf (Nat.coprime_one_right m) 0

theorem mean_independent {f g : ℕ → ℝ} {u v : ℝ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hf : periodicAt f m) (hg : periodicAt g n) (co : m.Coprime n) (fu : HasMean f u) (gv : HasMean g v) :
    HasMean (fun x => f x*g x) (u*v) := by
  have uf : average f m = u := tendsto_nhds_unique (mean_periodic hm hf) fu
  have vg : average g n = v := tendsto_nhds_unique (mean_periodic hn hg) gv
  have h := mean_sum (range n) _ _ (fun b _ => mean_scale (g b) (mean_periodic_residue hm hn hf co b))
  have mass : (∑ b ∈ range n, g b * (average f m / n)) = u*v := by
    rw [←Finset.sum_mul,uf,←vg,average]
    ring
  rw [mass] at h
  apply mean_congr h
  intro x
  simp_rw [show ∀ b : ℕ, g b * (f x * mark (x ≡ b [MOD n])) = f x * (g b * mark (x ≡ b [MOD n])) by intros; ring]
  rw [←mul_sum,residue_expansion hn hg]

end FibSieve
