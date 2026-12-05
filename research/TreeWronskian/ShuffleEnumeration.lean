import AlternatingSelections
import ShuffleCrossing

namespace TreeWronskian

open Equiv Finset SignedReturns BinaryShuffle
open scoped BigOperators Classical

private theorem earlier_sum {n : ℕ} (j : Fin n) :
    (∑ i : Fin n, if i<j then 1 else 0)=j.val := by
  have h : univ.filter (fun i : Fin n => i<j)=Iio j := by ext; simp
  rw [←sum_filter,h]
  simp [Fin.card_Iio]

theorem crossCount_indices {m n : ℕ} (S : Selection m n) :
    crossCount S + (∑ i : Fin m, i.val) = ∑ i : Fin m, (leftOrder S i).val := by
  have h (i : Fin m) : (leftOrder S i).val =
      i.val + ∑ j : Fin n, if rightOrder S j<leftOrder S i then 1 else 0 := by
    rw [←earlier_sum (leftOrder S i),←Equiv.sum_comp (shuffle S) (fun a => if a<leftOrder S i then 1 else 0),Fin.sum_univ_add]
    simp only [shuffle_left,shuffle_right,OrderEmbedding.lt_iff_lt,earlier_sum]
  have hc : crossCount S = ∑ i : Fin m, ∑ j : Fin n, if rightOrder S j<leftOrder S i then 1 else 0 := by
    unfold crossCount
    rw [card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : rightOrder S j<leftOrder S i <;> simp [crosses,h]
  simp_rw [h]
  rw [hc,sum_add_distrib,add_comm]

def triangleIndex (m : ℕ) := ∑ i : Fin m, i.val

theorem triangle_step (m : ℕ) : triangleIndex (m+1)=triangleIndex m+m := by
  unfold triangleIndex
  rw [Fin.sum_univ_castSucc]
  rfl

theorem triangle_even (m : ℕ) : (-1 : ℤ)^triangleIndex (2*m)=(-1)^m := by
  induction m with
  | zero => simp [triangleIndex]
  | succ m ih =>
    rw [show 2*(m+1)=(2*m+1)+1 by omega,triangle_step,triangle_step,pow_add,pow_add,ih,
      pow_succ (-1 : ℤ) (2*m),(even_two_mul m).neg_one_pow,pow_succ]
    ring

theorem triangle_odd (m : ℕ) : (-1 : ℤ)^triangleIndex (2*m+1)=(-1)^m := by
  rw [triangle_step,pow_add,triangle_even,(even_two_mul m).neg_one_pow,mul_one]

theorem one_shuffle_weight {m n : ℕ} (S : Selection m n) :
    (Perm.sign (shuffle S) : ℤ) * (-1 : ℤ)^triangleIndex m =
      ∏ v ∈ S.val.map Fin.valEmbedding, (-1 : ℤ)^v := by
  rw [shuffle_cross_count,←pow_add,triangleIndex,crossCount_indices,prod_map,←Finset.prod_pow_eq_pow_sum]
  have h : univ.image (leftOrder S)=S.val := image_orderEmbOfFin_univ S.val S.property
  rw [←h,prod_image (leftOrder S).injective.injOn]
  rfl

theorem sign_sum_weighted (m n : ℕ) :
    (∑ S : Selection m n, (Perm.sign (shuffle S) : ℤ)) * (-1 : ℤ)^triangleIndex m = altSelections (m+n) m := by
  rw [sum_mul,altSelections]
  apply sum_bij (fun (S : Selection m n) _ => S.val.map Fin.valEmbedding)
  · intro S _
    apply mem_powersetCard.mpr
    refine ⟨?_,by simp [S.property]⟩
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact mem_range.mpr y.isLt
  · intro S _ R _ h
    exact Subtype.ext ((Finset.map_injective Fin.valEmbedding) h)
  · intro s hs
    have hbound := (mem_powersetCard.mp hs).1
    let u := univ.filter fun v : Fin (m+n) => v.val ∈ s
    have he : u.map Fin.valEmbedding=s := by
      ext x
      constructor
      · intro hx
        obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hv).2
      · intro hx
        exact mem_map.mpr ⟨⟨x,mem_range.mp (hbound hx)⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    have hc := congrArg Finset.card he
    simp only [card_map,(mem_powersetCard.mp hs).2] at hc
    exact ⟨⟨u,hc⟩,mem_univ _,he⟩
  · exact fun S _ => one_shuffle_weight S

private theorem signed_square (x : ℤ) (k : ℕ) : (-1 : ℤ)^k*((-1)^k*x)=x := by
  rw [←mul_assoc,←pow_add,←two_mul,(even_two_mul k).neg_one_pow,one_mul]

theorem shuffle_sum_formula (m n : ℕ) : (∑ S : Selection m n, (Perm.sign (shuffle S) : ℤ)) =
    if m%2=1 ∧ n%2=1 then 0 else ((m/2+n/2).choose (m/2) : ℤ) := by
  let k := m/2
  let l := n/2
  have hm : m=2*k ∨ m=2*k+1 := by dsimp [k]; omega
  have hn : n=2*l ∨ n=2*l+1 := by dsimp [l]; omega
  have hx : (∑ S : Selection m n, (Perm.sign (shuffle S) : ℤ)) =
      (-1 : ℤ)^triangleIndex m * altSelections (m+n) m := by
    rw [←sign_sum_weighted,mul_comm (∑ _,_),signed_square]
  rw [hx]
  rcases hm with hm|hm <;> rcases hn with hn|hn
  · rw [hm,hn,show 2*k+2*l=2*(k+l) by ring,altSelections_even,triangle_even,signed_square]
    simp
  · rw [hm,hn,show 2*k+(2*l+1)=2*(k+l)+1 by ring,altSelections_odd_even,triangle_even,signed_square]
    simp [show (2*l+1)/2=l by omega]
  · rw [hm,hn,show 2*k+1+2*l=2*(k+l)+1 by ring,altSelections_odd_odd,triangle_odd,signed_square]
    simp [show (2*k+1)/2=k by omega]
  · rw [hm,hn,show 2*k+1+(2*l+1)=2*(k+l+1) by ring,altSelections_odd,mul_zero]
    simp

end TreeWronskian
