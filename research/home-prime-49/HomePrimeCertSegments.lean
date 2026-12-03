import HomePrimeCertCore

/-! Short independent arithmetic checks for elliptic curve order certificates. -/
namespace HomePrimeCert
open Hex.ECPP

/-- A residue point represents a fixed multiple of the starting point in every prime field
obtained by reducing the certificate modulo a divisor of the modulus. -/
def Represents (n a b m : ℕ) (Q R : Point) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ∣ n → ∀ V : (shortCurve p a b).toAffine.Point,
    Q.Rep p a b V → R.Rep p a b (m • V)

theorem origin (n a b : ℕ) (Q : Point) : Represents n a b 0 Q .infinity := by
  intro p inst hd V hV
  change (0 : ℕ) • V = 0
  simp

/-- Replay one short block of bits and join it to the established scalar prefix. -/
theorem block {n a b m s m' k : ℕ} {Q R S : Point} {ws : List ℕ}
    (hr : Represents n a b m Q R) (hn : 0 < n)
    (hs : replayBits n a b s Q k R ws = some (S, []))
    (hm : 2^k*m+s%2^k=m') : Represents n a b m' Q S := by
  intro p inst hd V hV
  have h := replayBits_rep hd hn Q V hV k (m • V) (hr p hd V hV) hs
  simpa only [← hm, add_nsmul, mul_nsmul, smul_comm (2^k) m V] using h

theorem certify {n a b x y u q : ℕ} (hq : q.Prime)
    (h : (3 < n && (n % 6 == 1 || n % 6 == 5) &&
      onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 && 2*Nat.sqrt n + 1 < q) = true)
    (hz : Represents n a b q (.affine x y) .infinity) : n.Prime := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 := hz p hdvd P hP
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

end HomePrimeCert
#print axioms HomePrimeCert.certify
