import SplitEncoding

/-!
# How many inputs can collapse within a given budget?

All counting is over the actual source relation. Choose the first cuts and
record the digits outside one longest block together with the next state.
The bound on the next state permits induction on the remaining budget.
-/

namespace DecimalCollapse.Counting

open OMA.S_oeis_a293929 Encoding

noncomputable def easy (m L : ℕ) : Finset ℕ := by
  classical exact (Finset.range (10^L)).filter (CollapsesWith · m)

private theorem first {x m : ℕ} (h : CollapsesWith x m) :
    x < 10 ∨ ∃ y k, 0 < k ∧ k ≤ m ∧ Step x y k ∧ CollapsesWith y (m-k) := by
  obtain ⟨r,z,c,hx,hz,hs,hc⟩ := h
  cases r with
  | zero => exact .inl (hx ▸ hz)
  | succ r =>
    have hp := hs 0 (Nat.succ_pos r)
    rw [hx] at hp
    have hcost := hp.1
    rw [Finset.sum_range_succ'] at hc
    exact .inr ⟨z 1, c 0, hcost, by omega, hp, r, fun i => z (i+1), fun i => c (i+1),
      rfl, hz, fun i hi => hs (i+1) (by omega), by dsimp only; omega⟩

private def words (L : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => ((Finset.range (L+1)) ×ˢ words L k).image (fun p => p.1 :: p.2)

private theorem mem_words {L : ℕ} (s : List ℕ) (h : ∀ d ∈ s, d ≤ L) :
    s ∈ words L s.length := by
  induction s with
  | nil => simp [words]
  | cons a s ih =>
    apply Finset.mem_image.mpr
    exact ⟨(a,s), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h _ List.mem_cons_self)),
        ih (fun d hd => h _ (List.mem_cons_of_mem _ hd))⟩, rfl⟩

private theorem card_words (L k : ℕ) : (words L k).card ≤ (L+1)^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    apply Finset.card_image_le.trans
    simpa [Finset.card_product, pow_succ', Nat.mul_comm] using Nat.mul_le_mul_left (L+1) ih

private def shapes (k L : ℕ) : Finset (ℕ × List ℕ) :=
  ((Finset.range (k+1)) ×ˢ words L k).filter fun p =>
    p.2.sum ≤ L ∧ L ≤ (k+1)*(L-p.2.sum)

private theorem card_shapes (k L D : ℕ) (hL : L ≤ D) :
    (shapes k L).card ≤ (2*(D+1))^k := by
  have hk : k+1 ≤ 2^k := Nat.lt_two_pow_self
  calc
    (shapes k L).card ≤ ((Finset.range (k+1)) ×ˢ words L k).card := Finset.card_filter_le _ _
    _ = (k+1)*(words L k).card := by simp
    _ ≤ 2^k*(D+1)^k := Nat.mul_le_mul hk ((card_words L k).trans (Nat.pow_le_pow_left (by omega) k))
    _ = _ := (mul_pow _ _ _).symm

private noncomputable def part (m k L : ℕ) (p : ℕ × List ℕ) : Finset ℕ :=
  ((easy (m-k) (L-p.2.sum+k)) ×ˢ Finset.range (10^p.2.sum)).image
    (fun a => decode L p.1 p.2 a.1 a.2)

private noncomputable def group (m k L : ℕ) : Finset ℕ :=
  (shapes k L).biUnion (part m k L)

private theorem cover (m L : ℕ) :
    easy m L ⊆ Finset.range 10 ∪ (Finset.range m).biUnion (fun i => group m (i+1) L) := by
  classical
  intro x hx
  obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hx
  have hsize := Finset.mem_range.mp hx
  rcases first hc with h | ⟨y,k,hk,hm,hs,hy⟩
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
  · obtain ⟨j,s,u,hj,hlen,hsum,hlong,hu,hylt,he⟩ := encode_step hsize hs
    have hw : s ∈ words L k := hlen ▸ mem_words s
      (fun d hd => (List.single_le_sum (fun _ _ => Nat.zero_le _) d hd).trans hsum)
    have hshape : (j,s) ∈ shapes k L := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hw⟩, hsum, hlong⟩
    have hnext : y ∈ easy (m-k) (L-s.sum+k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hylt, hy⟩
    have hg : x ∈ group m k L := Finset.mem_biUnion.mpr ⟨(j,s), hshape,
      Finset.mem_image.mpr ⟨(y,u), Finset.mem_product.mpr ⟨hnext, Finset.mem_range.mpr hu⟩, he⟩⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k-1, Finset.mem_range.mpr (by omega), by simpa [Nat.sub_add_cancel hk] using hg⟩)

private theorem exponent_bound {L m k s : ℕ} (hk : k ≤ m) (hs : s ≤ L)
    (hw : L ≤ (k+1)*(L-s)) :
    s + ((L-s+k) - (L-s+k)/2^(m-k)) ≤ k + (L-L/2^m) := by
  have htwo : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have hl : L ≤ (L-s+k)*2^k :=
    hw.trans (by calc (k+1)*(L-s) ≤ 2^k*(L-s+k) := Nat.mul_le_mul htwo (by omega)
                      _ = _ := Nat.mul_comm _ _)
  have hn : L/2^m*2^(m-k)*2^k ≤ L := by
    rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    exact Nat.div_mul_le_self _ _
  have hfloor : L/2^m ≤ (L-s+k)/2^(m-k) := by
    apply (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < 2) _)).mpr
    exact Nat.le_of_mul_le_mul_right (hn.trans hl) (pow_pos (by decide : 0 < 2) _)
  have := Nat.div_le_self (L-s+k) (2^(m-k))
  have := Nat.div_le_self L (2^m)
  omega

private theorem part_card {m k L D K : ℕ} {p : ℕ × List ℕ} (hp : p ∈ shapes k L)
    (hk : k ≤ m) (hD : L+m ≤ D)
    (ih : ∀ l, l+(m-k) ≤ D → (easy (m-k) l).card ≤ 10*K^(m-k)*10^(l-l/2^(m-k))) :
    (part m k L p).card ≤ 10*K^(m-k)*10^k*10^(L-L/2^m) := by
  obtain ⟨_,hs,hw⟩ := Finset.mem_filter.mp hp
  let s := p.2.sum
  let v := L-s+k
  have hlen : v+(m-k) ≤ D := by dsimp [v,s]; omega
  have he := exponent_bound hk hs hw
  calc
    (part m k L p).card ≤ ((easy (m-k) v) ×ˢ Finset.range (10^s)).card := Finset.card_image_le
    _ = (easy (m-k) v).card * 10^s := by simp
    _ ≤ (10*K^(m-k)*10^(v-v/2^(m-k))) * 10^s := Nat.mul_le_mul_right _ (ih _ hlen)
    _ = (10*K^(m-k))*10^(s+(v-v/2^(m-k))) := by rw [pow_add]; ring
    _ ≤ (10*K^(m-k))*10^(k+(L-L/2^m)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
    _ = _ := by rw [pow_add]; ring

private theorem group_card {t i L D M : ℕ} (hi : i < t+1) (hD : L+(t+1) ≤ D)
    (ih : ∀ l, l+((t+1)-(i+1)) ≤ D →
      (easy ((t+1)-(i+1)) l).card ≤
      10*(20*(D+1)*(M+1))^((t+1)-(i+1))*10^(l-l/2^((t+1)-(i+1)))) :
    (group (t+1) (i+1) L).card ≤
      10*10^(L-L/2^(t+1))*(20*(D+1))*(20*(D+1)*(M+1))^t := by
  let m := t+1
  let k := i+1
  let P := 20*(D+1)
  let K := P*(M+1)
  let V := 10^(L-L/2^m)
  let B := 10*K^(m-k)*10^k*V
  have hpart (p) (hp : p ∈ shapes k L) : (part m k L p).card ≤ B :=
    part_card hp (by dsimp [k,m]; omega) hD ih
  have hpK : P ≤ K := Nat.le_mul_of_pos_right P (Nat.succ_pos M)
  have hpow : P^k * K^(m-k) ≤ P*K^t := by
    have he : i+(m-k) = t := by dsimp [m,k]; omega
    calc P^k*K^(m-k) = P*(P^i*K^(m-k)) := by dsimp [k]; rw [pow_succ]; ring
      _ ≤ P*(K^i*K^(m-k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpK _))
      _ = _ := by rw [← pow_add, he]
  calc
    (group m k L).card ≤ ∑ p ∈ shapes k L, (part m k L p).card := Finset.card_biUnion_le
    _ ≤ (shapes k L).card * B := Finset.sum_le_card_nsmul _ _ _ hpart
    _ ≤ (2*(D+1))^k * B := Nat.mul_le_mul_right _ (card_shapes _ _ _ (by omega))
    _ = (10*V)*(P^k*K^(m-k)) := by
      dsimp only [B, P]
      have he : 20*(D+1) = (2*(D+1))*10 := by ring
      rw [he, mul_pow (2*(D+1)) 10 k]; ring
    _ ≤ (10*V)*(P*K^t) := Nat.mul_le_mul_left _ hpow
    _ = _ := by change (10*V)*(P*K^t) = 10*V*P*K^t; ring

private theorem uniform (D M m : ℕ) (hm : m ≤ M) (L : ℕ) (hD : L+m ≤ D) :
    (easy m L).card ≤ 10*(20*(D+1)*(M+1))^m*10^(L-L/2^m) := by
  induction m using Nat.strong_induction_on generalizing L with
  | _ m ih =>
    cases m with
    | zero => simpa using Finset.card_le_card (cover 0 L)
    | succ t =>
      let P := 20*(D+1)
      let K := P*(M+1)
      let V := 10^(L-L/2^(t+1))
      let B := 10*V*P*K^t
      have hb (i) (hi : i ∈ Finset.range (t+1)) : (group (t+1) (i+1) L).card ≤ B := by
        have hii := Finset.mem_range.mp hi
        apply group_card hii hD
        exact fun l hl => ih _ (by omega) (by omega) l hl
      have hpos : 10 ≤ B := by
        have h : 0 < V*P*K^t := by dsimp [V,P,K]; positivity
        dsimp only [B]; nlinarith
      have hM : (t+1+1)*P ≤ K := by
        dsimp only [K]
        rw [Nat.mul_comm P]
        exact Nat.mul_le_mul_right P (by omega)
      calc
        (easy (t+1) L).card ≤ _ := Finset.card_le_card (cover _ _)
        _ ≤ (Finset.range 10).card + ((Finset.range (t+1)).biUnion
              (fun i => group (t+1) (i+1) L)).card := Finset.card_union_le _ _
        _ ≤ 10 + ∑ i ∈ Finset.range (t+1), (group (t+1) (i+1) L).card := by
          simp only [Finset.card_range]; exact Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ 10 + (t+1)*B := by
          apply Nat.add_le_add_left
          simpa using Finset.sum_le_card_nsmul (Finset.range (t+1)) _ B hb
        _ ≤ B+(t+1)*B := Nat.add_le_add_right hpos _
        _ = (t+1+1)*B := by ring
        _ = (10*V*K^t)*((t+1+1)*P) := by dsimp only [B]; ring
        _ ≤ (10*V*K^t)*K := Nat.mul_le_mul_left _ hM
        _ = _ := by change (10*V*K^t)*K = 10*K^(t+1)*V; rw [pow_succ]; ring

/-- A finite bound for the number of `x < 10^L` that need at most `m` signs. -/
theorem easy_card (m L : ℕ) :
    (easy m L).card ≤ 10*(20*(L+m+1)*(m+1))^m*10^(L-L/2^m) :=
  uniform (L+m) m m le_rfl L le_rfl

end DecimalCollapse.Counting
