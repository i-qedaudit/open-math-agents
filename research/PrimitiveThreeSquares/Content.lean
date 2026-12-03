import OMAStatements.S_oeis_a223734
import Mathlib

/-! Primitive triples and their square multiples. -/

namespace ThreeSquareContent
open OMA.S_oeis_a223734

abbrev T := ℕ × ℕ × ℕ

def value (t : T) : ℕ := t.1^2+t.2.1^2+t.2.2^2
def content (t : T) : ℕ := t.1.gcd (t.2.1.gcd t.2.2)
def ordered (t : T) : Prop := 0<t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤t.2.2
def raw (n : ℕ) : Set T := {t | ordered t ∧ value t=n}
def layer (n d : ℕ) : Set T := {t | t ∈ raw n ∧ content t=d}
def scale (d : ℕ) (t : T) : T := (d*t.1,d*t.2.1,d*t.2.2)
def divide (d : ℕ) (t : T) : T := (t.1/d,t.2.1/d,t.2.2/d)

theorem mem_primitive (n : ℕ) (t : T) :
    t ∈ reps n ↔ ordered t ∧ value t=n ∧ content t=1 := by
  simp [reps,ordered,value,content,and_assoc]

theorem value_scale (d : ℕ) (t : T) : value (scale d t)=d^2*value t := by
  simp [value,scale]; ring

theorem content_scale (d : ℕ) (t : T) : content (scale d t)=d*content t := by
  simp [content,scale,Nat.gcd_mul_left]

theorem ordered_scale {d : ℕ} (hd : 0 < d) (t : T) : ordered (scale d t) ↔ ordered t := by
  simp [ordered,scale,mul_pos_iff_of_pos_left hd,Nat.mul_le_mul_left_iff hd]

theorem divide_scale {d : ℕ} (hd : 0 < d) (t : T) : divide d (scale d t)=t := by
  rcases t with ⟨x,y,z⟩
  simp [divide,scale,Nat.mul_div_cancel_left _ hd]

theorem scale_injective {d : ℕ} (hd : 0 < d) : Function.Injective (scale d) :=
  Function.LeftInverse.injective (g:=divide d) (divide_scale hd)

theorem restore (t : T) : scale (content t) (divide (content t) t)=t := by
  rcases t with ⟨x,y,z⟩
  let d := x.gcd (y.gcd z)
  have dx : d ∣ x := Nat.gcd_dvd_left _ _
  have du : d ∣ y.gcd z := Nat.gcd_dvd_right _ _
  have dy : d ∣ y := du.trans (Nat.gcd_dvd_left _ _)
  have dz : d ∣ z := du.trans (Nat.gcd_dvd_right _ _)
  change (d*(x/d),d*(y/d),d*(z/d))=(x,y,z)
  rw [Nat.mul_div_cancel' dx,Nat.mul_div_cancel' dy,Nat.mul_div_cancel' dz]

theorem normalize {n : ℕ} {t : T} (ht : t ∈ raw n) :
    0 < content t ∧ (content t)^2 ∣ n ∧ divide (content t) t ∈ reps (n/(content t)^2) := by
  obtain ⟨ord,wt⟩ := ht
  have hd : 0 < content t := Nat.gcd_pos_of_pos_left _ ord.1
  let u := divide (content t) t
  have restored : scale (content t) u=t := restore t
  have val : n=(content t)^2*value u :=
    wt.symm.trans ((congrArg value restored.symm).trans (value_scale _ _))
  have con : content t=content t*content u :=
    (congrArg content restored.symm).trans (content_scale _ _)
  have cu : content u=1 := by
    apply Nat.eq_of_mul_eq_mul_left hd
    simpa using con.symm
  refine ⟨hd,⟨value u,val⟩,(mem_primitive _ _).mpr ⟨?_,?_,cu⟩⟩
  · apply (ordered_scale hd u).mp; rwa [restored]
  · rw [val,Nat.mul_div_cancel_left _ (pow_pos hd 2)]

theorem layer_image {n d : ℕ} (hd : 0 < d) (dn : d^2 ∣ n) :
    layer n d = scale d '' reps (n/d^2) := by
  ext t
  constructor
  · rintro ⟨rawt,ct⟩
    obtain ⟨_,_,mem⟩ := normalize rawt
    rw [ct] at mem
    exact ⟨divide d t,mem,ct ▸ restore t⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨ord,wt,cu⟩ := (mem_primitive _ _).mp hu
    exact ⟨⟨(ordered_scale hd u).mpr ord,
      (value_scale _ _).trans (by rw [wt,Nat.mul_div_cancel' dn])⟩,by rw [content_scale,cu,Nat.mul_one]⟩

theorem layer_size {n d : ℕ} (hd : 0 < d) (dn : d^2 ∣ n) :
    (layer n d).encard=(reps (n/d^2)).encard := by
  rw [layer_image hd dn,(scale_injective hd).encard_image]

end ThreeSquareContent
