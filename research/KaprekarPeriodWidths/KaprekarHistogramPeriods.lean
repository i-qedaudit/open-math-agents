import KaprekarHistograms

/-! Bijection between ordinary integers and histograms on each exact-period stratum. -/
namespace KaprekarHistogramPeriods
open KaprekarHistograms KaprekarWidth KaprekarNatural KaprekarDigits Function

private theorem readback {b : ℕ} (hb : 2≤b) (w : List ℤ) (v : valid b w) :
    digits b (Nat.ofDigits b (w.map Int.toNat))=trim w := by
  induction w using List.reverseRecOn with
  | nil => simp [digits,trim]
  | append_singleton w a ih =>
    have va := v a (by simp)
    by_cases eq : a=0
    · subst a
      simpa [trim,Nat.ofDigits_append_zero] using ih (fun d hd => v d (by simp [hd]))
    · have ne : a.toNat ≠ 0 := by omega
      have bound : ∀ d∈(w++[a]).map Int.toNat, d<b := by
        intro d hd
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
        have := v j hj
        omega
      have top : ∀ h : (w++[a]).map Int.toNat ≠ [], ((w++[a]).map Int.toNat).getLast h ≠ 0 := by
        simpa [List.getLast_concat] using (fun _ : w.map Int.toNat ++ [a.toNat] ≠ [] => ne)
      rw [digits,Nat.digits_ofDigits _ (by omega) _ bound top,List.map_map]
      have back : ((w++[a]).map fun d => (d.toNat:ℤ)) = w++[a] := by
        apply List.map_congr_left (l:=w++[a]) (g:=id) (fun d hd => Int.toNat_of_nonneg (v d hd).1) |>.trans
        exact List.map_id _
      simpa [trim,eq,Function.comp_def] using back

def decode (b : ℕ) (h : Hist b) := Nat.ofDigits b ((fixed b (spell h)).map Int.toNat)

theorem digits_decode {b : ℕ} (hb : 2≤b) (h : Hist b) :
    digits b (decode b h)=ordinary b (spell h) :=
  readback hb _ (fixed_valid (by exact_mod_cast hb) _)

private theorem injective_digits (b : ℕ) : Function.Injective (digits b) := by
  intro x y h
  have eq := congrArg (fun w : List ℤ => Nat.ofDigits b (w.map Int.toNat)) h
  simpa [digits,List.map_map,Function.comp_def,Nat.ofDigits_digits] using eq

theorem factor_integer {b : ℕ} (hb : 2≤b) : decode b ∘ encode b = step b := by
  funext n
  apply injective_digits b
  rw [Function.comp_apply,digits_decode hb,natural_step hb]
  exact same_step (valid_spell _) (valid_digits hb n) (hist_spell _)

theorem factor_hist {b : ℕ} (hb : 2≤b) : encode b ∘ decode b = advance b := by
  funext h
  simp only [Function.comp_apply,encode,digits_decode hb,advance]

theorem transfer {A D : Type*} (e : A → D) (g : D → A) {k : ℕ} :
    Set.BijOn e {x | minimalPeriod (g ∘ e) x=k+1} {y | minimalPeriod (e ∘ g) y=k+1} := by
  let F := g ∘ e
  let G := e ∘ g
  have periodF {x : A} (hx : minimalPeriod F x=k+1) : F^[k+1] x=x :=
    hx ▸ isPeriodicPt_minimalPeriod F x
  have periodG {y : D} (hy : minimalPeriod G y=k+1) : G^[k+1] y=y :=
    hy ▸ isPeriodicPt_minimalPeriod G y
  refine ⟨fun x hx => (factor_period e g x (Nat.succ_pos k) (periodF hx)).trans hx, ?_, ?_⟩
  · intro x hx y hy equal
    have first : F x=F y := congrArg g equal
    rw [← periodF hx, ← periodF hy,Function.iterate_succ_apply,Function.iterate_succ_apply,first]
  · intro y hy
    have ret := periodG hy
    let u := G^[k] y
    have mem : y ∈ periodicPts G := ⟨k+1,Nat.succ_pos k,ret⟩
    have same : minimalPeriod G u=k+1 := (minimalPeriod_apply_iterate mem k).trans hy
    refine ⟨g u,(factor_period g e u (Nat.succ_pos k) (periodG same)).trans same,?_⟩
    exact (Function.iterate_succ_apply' G k y).symm.trans ret

theorem bijection {b : ℕ} (hb : 2≤b) (k : ℕ) :
    Set.BijOn (encode b) {n | minimalPeriod (step b) n=k+1}
      {h | minimalPeriod (advance b) h=k+1} := by
  simpa only [factor_integer hb,factor_hist hb] using transfer (encode b) (decode b) (k:=k)

theorem width_encode {b : ℕ} (hb : 2≤b) (n : ℕ) :
    width b (encode b n)=(b.digits n).length :=
  (width_hist (valid_digits hb n)).trans (List.length_map _)

theorem at_width {b : ℕ} (hb : 2≤b) (k w : ℕ) :
    Set.BijOn (encode b) {n | minimalPeriod (step b) n=k+1 ∧ (b.digits n).length=w}
      {h | minimalPeriod (advance b) h=k+1 ∧ width b h=w} := by
  obtain ⟨a,i,s⟩ := bijection hb k
  refine ⟨fun n hn => ⟨a hn.1,(width_encode hb n).trans hn.2⟩,
    fun _ h _ j e => i h.1 j.1 e,?_⟩
  intro h hh
  obtain ⟨n,hn,rfl⟩ := s hh.1
  exact ⟨n,⟨hn,(width_encode hb n).symm.trans hh.2⟩,rfl⟩

end KaprekarHistogramPeriods
