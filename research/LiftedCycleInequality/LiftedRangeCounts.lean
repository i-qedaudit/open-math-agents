import OddFixedFrame
import FixedCounter

/-! Equal cumulative digit counts at opposite full-block boundaries in a Kaprekar lift. -/
namespace LiftedRangeCounts
open LiftCore LiftBags LiftLayers LiftOrbit OddFixedFrame

private theorem append_block (B : ℤ) (t : ℕ) (u : Word) :
    layers B (t+1) u=layers B t u++u.map (fun d => (t:ℤ)*B+d) := by
  rw [layers,List.finRange_succ_last,List.flatMap_append,List.flatMap_map]
  simp [layers]

private theorem length_layers (B : ℤ) (t : ℕ) (u : Word) : (layers B t u).length=t*u.length := by
  simp [layers,List.length_flatMap]

theorem prefix_blocks {B : ℤ} (hb : 0 < B) {u : Word} (bd : bounded B u) (q n : ℕ) :
    (layers B (q+n) u).countP (fun d => decide (d≤(q:ℤ)*B))=q*u.length := by
  induction n with
  | zero =>
    rw [Nat.add_zero,←length_layers B q u]
    exact List.countP_eq_length.mpr (fun d hd => decide_eq_true (layers_bound hb bd d hd).2)
  | succ n ih =>
    rw [Nat.add_succ,append_block,List.countP_append,ih]
    have empty : (u.map (fun d => ((q+n:ℕ):ℤ)*B+d)).countP (fun d => decide (d≤(q:ℤ)*B))=0 := by
      apply List.countP_eq_zero.mpr
      intro d hd
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
      have pos := (bd a ha).1
      have inc : (q:ℤ)*B ≤ ((q+n:ℕ):ℤ)*B := mul_le_mul_of_nonneg_right (by push_cast; omega) hb.le
      simp only [decide_eq_true_eq]
      omega
    rw [empty,Nat.add_zero]

theorem suffix_blocks {B : ℤ} (hb : 0 < B) {u : Word} (bd : bounded B u) (n q : ℕ) :
    (layers B (n+q) u).countP (fun d => decide ((n:ℤ)*B<d))=q*u.length := by
  induction q with
  | zero =>
    rw [Nat.add_zero,Nat.zero_mul]
    apply List.countP_eq_zero.mpr
    intro d hd
    have hi := (layers_bound hb bd d hd).2
    simpa only [decide_eq_true_eq,not_lt] using hi
  | succ q ih =>
    rw [Nat.add_succ,append_block,List.countP_append,ih,Nat.succ_mul]
    congr 1
    rw [←List.length_map (f:=fun d : ℤ => ((n+q:ℕ):ℤ)*B+d) (as:=u)]
    apply List.countP_eq_length.mpr
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    have pos := (bd a ha).1
    have inc : (n:ℤ)*B ≤ ((n+q:ℕ):ℤ)*B := mul_le_mul_of_nonneg_right (by push_cast; omega) hb.le
    exact decide_eq_true (by omega)

/-- A cut inside block q includes that block's original prefix. -/
theorem partial_blocks {B : ℤ} (hb : 0 < B) {u : Word} (bd : bounded B u)
    (q n : ℕ) {a : ℤ} (lo : 0 ≤ a) (hi : a < B) :
    (layers B (q+1+n) u).countP (fun d => decide (d≤(q:ℤ)*B+a))=
      q*u.length+u.countP (fun d => decide (d≤a)) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,append_block,List.countP_append]
    have first : (layers B q u).countP (fun d => decide (d≤(q:ℤ)*B+a))=(layers B q u).length :=
      List.countP_eq_length.mpr (fun d hd => decide_eq_true (by have := (layers_bound hb bd d hd).2; omega))
    rw [first,length_layers,List.countP_map]
    congr 2
    funext d
    change decide ((q:ℤ)*B+d≤(q:ℤ)*B+a)=decide (d≤a)
    simp
  | succ n ih =>
    rw [Nat.add_succ,append_block,List.countP_append,ih]
    have empty : (u.map (fun d => ((q+1+n:ℕ):ℤ)*B+d)).countP (fun d => decide (d≤(q:ℤ)*B+a))=0 := by
      apply List.countP_eq_zero.mpr
      intro d hd
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
      have pos := (bd x hx).1
      have lim : ((q:ℤ)+1)*B ≤ ((q+1+n:ℕ):ℤ)*B := mul_le_mul_of_nonneg_right (by push_cast; omega) hb.le
      rw [add_mul,one_mul] at lim
      simp only [decide_eq_true_eq]
      omega
    rw [empty,Nat.add_zero]

theorem block_masses {B : ℕ} (hb : 0 < B) {x : Bag} (bd : bounded B (asc x)) {r t : ℕ} (rt : r ≤ t) :
    (raised B t x).countP (fun d => d≤(r:ℤ)*B)=r*x.card ∧
    (raised B t x).countP (fun d => ((t-r:ℕ):ℤ)*B<d)=r*x.card := by
  have low := prefix_blocks (by exact_mod_cast hb : 0 < (B:ℤ)) bd r (t-r)
  have high := suffix_blocks (by exact_mod_cast hb : 0 < (B:ℤ)) bd (t-r) r
  rw [show r+(t-r)=t by omega] at low
  rw [Nat.sub_add_cancel rt] at high
  constructor
  · simpa [raised,bag,asc] using low
  · simpa [raised,bag,asc] using high

private theorem copies (p : ℤ → Prop) [DecidablePred p] (n : ℕ) (d : ℤ) :
    (n • ({d}:Bag)).countP p=if p d then n else 0 := by
  rw [←bag_replicate,Multiset.coe_countP,List.countP_replicate]
  simp

theorem integer_cut {B t r s n : ℕ} (hb : 0 < B) (hr : 0 < r) (space : r+r ≤ t)
    {x : Bag} (bd : bounded B (asc x)) (form : hist (t*B) n=outer (t*B) s (raised B t x)) :
    let b := t*B+1
    let i := r*B
    let u := (t-r)*B+1
    i < u ∧ u < b ∧ (Nat.digits b n).countP (fun d => decide (d ≤ i))=s+r*x.card ∧
      (Nat.digits b n).countP (fun d => decide (u ≤ d))=s+r*x.card := by
  have left := Nat.mul_le_mul_right B (show r ≤ t-r by omega)
  have right := Nat.mul_lt_mul_of_pos_right (show t-r < t by omega) hb
  have ld : (r:ℤ)*B < (t*B:ℕ) := by exact_mod_cast lt_of_le_of_lt left right
  have rd : ((t-r:ℕ):ℤ)*B < (t*B:ℕ) := by exact_mod_cast right
  have rp : (0:ℤ) ≤ (r:ℤ)*B := by positivity
  have sp : (0:ℤ) ≤ ((t-r:ℕ):ℤ)*B := by positivity
  obtain ⟨low,high⟩ := block_masses hb bd (r:=r) (t:=t) (by omega)
  have lo : (hist (t*B) n).countP (fun d => d≤(r:ℤ)*B)=s+r*x.card := by
    rw [form,outer,Multiset.countP_add,Multiset.countP_add,copies,copies,low]
    simp only [if_pos rp,if_neg (not_le.mpr ld),Nat.add_zero]
  have hi : (hist (t*B) n).countP (fun d => ((t-r:ℕ):ℤ)*B<d)=s+r*x.card := by
    rw [form,outer,Multiset.countP_add,Multiset.countP_add,copies,copies,high]
    simp only [if_neg (not_lt.mpr sp),if_pos rd,Nat.zero_add]
    omega
  dsimp only
  refine ⟨by omega,by omega,?_,?_⟩
  · have toNat (i : ℕ) : (hist (t*B) n).countP (fun d => d≤(i:ℤ))=
        (Nat.digits (t*B+1) n).countP (fun d => decide (d ≤ i)) := by
      simp [hist,KaprekarNatural.digits,List.countP_map,Function.comp_def]
    rw [←Nat.cast_mul,toNat] at lo
    exact lo
  · have toNat (u : ℕ) : (hist (t*B) n).countP (fun d => (u:ℤ)<d)=
        (Nat.digits (t*B+1) n).countP (fun d => decide (u+1 ≤ d)) := by
      simp [hist,KaprekarNatural.digits,List.countP_map,Function.comp_def]
    rw [←Nat.cast_mul,toNat] at hi
    exact hi

theorem violates {B t s n : ℕ} (hb : 0 < B) (ht : 2 ≤ t) {x : Bag} (bd : bounded B (asc x))
    (form : hist (t*B) n=outer (t*B) s (raised B t x)) : ¬ FixedCounter.inequality (t*B+1) n := by
  obtain ⟨sep,top,low,high⟩ := integer_cut (r:=1) hb (by decide) (by omega) bd form
  intro ok
  exact ok ⟨1*B,lt_trans sep top⟩ ⟨(t-1)*B+1,top⟩ sep (low.trans high.symm)

end LiftedRangeCounts
