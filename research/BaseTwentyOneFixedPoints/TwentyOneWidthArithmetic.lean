import KaprekarDigits

/-! Coprime representations and the exact conductor for primitive widths in base 21. -/
namespace TwentyOneWidthArithmetic

def possible (w : ℕ) := ∃ k t : ℕ, 0 < k ∧ Nat.Coprime k t ∧
    (w=2+35*k+4*t ∨ w=2+35*k+25*t)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem residues : ∀ r : Fin 1463, ∃ i : Fin 4,
    Nat.Coprime 1463 (4*(i.val+1)*r.val+1462) := by decide

/-- Find a small coprime multiplier congruent to three modulo four. -/
theorem avoiding (M : ℕ) (large : 665 ≤ M) :
    ∃ u : ℕ, 0 < u ∧ u%4=3 ∧ 35*u ≤ M ∧ Nat.Coprime u M := by
  by_cases seven : 7 ∣ M
  · by_cases eleven : 11 ∣ M
    · by_cases nineteen : 19 ∣ M
      · have a : 77 ∣ M := (by decide : Nat.Coprime 7 11).mul_dvd_of_dvd_of_dvd seven eleven
        have all : 1463 ∣ M := (by decide : Nat.Coprime 77 19).mul_dvd_of_dvd_of_dvd a nineteen
        obtain ⟨v,rfl⟩ := all
        let r : Fin 1463 := ⟨v%1463,Nat.mod_lt _ (by decide)⟩
        obtain ⟨i,good⟩ := residues r
        let A := 4*(i.val+1)
        let u := A*v-1
        have lim := i.isLt
        have vp : 0 < v := by omega
        have props : 0 < u ∧ u%4=3 ∧ 35*u ≤ 1463*v ∧ u+1=A*v := by
          dsimp [u,A]
          interval_cases h : i.val <;> omega
        have reduced : A*v+1462 ≡ A*(v%1463)+1462 [MOD 1463] :=
          (((Nat.mod_modEq v 1463).symm).mul_left A).add_right 1462
        have eq : u%1463=(A*(v%1463)+1462)%1463 := calc
          u%1463 = (u+1463)%1463 := by simp
          _ = (A*v+1462)%1463 := by rw [show u+1463=A*v+1462 by omega]
          _ = _ := reduced
        have cp : Nat.Coprime 1463 u := by
          rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,eq,←Nat.gcd_rec]
          exact good
        have cv : Nat.Coprime u v := by
          let d := Nat.gcd u v
          have du : d ∣ u := Nat.gcd_dvd_left _ _
          have dv : d ∣ A*v := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
          rw [←props.2.2.2] at dv
          exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right du).mpr dv)
        exact ⟨u,props.1,props.2.1,props.2.2.1,cp.symm.mul_right cv⟩
      · exact ⟨19,by decide,by decide,by omega,(by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr nineteen⟩
    · exact ⟨11,by decide,by decide,by omega,(by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr eleven⟩
  · exact ⟨7,by decide,by decide,by omega,(by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr seven⟩

private theorem common {M k t a b : ℕ} (eq : M=a*k+b*t) (co : Nat.Coprime k M) : Nat.Coprime k t := by
  have d : Nat.gcd k t ∣ M := by
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left k t) a)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right k t) b)
  exact Nat.eq_one_of_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ _) d)

private theorem odd_one {L : ℕ} (big : 665 ≤ L) (res : L%4=1) : possible (L+2) := by
  obtain ⟨u,up,ur,ub,co⟩ := avoiding L big
  let t := (L-35*u)/4
  have eq : L=35*u+4*t := by dsimp [t]; omega
  exact ⟨u,t,up,common eq co,Or.inl (by omega)⟩

private theorem even_six {L : ℕ} (big : 1330 ≤ L) (res : L%8=6) : possible (L+2) := by
  let M := L/2
  obtain ⟨u,up,ur,ub,co⟩ := avoiding M (by dsimp [M]; omega)
  let t := (M-35*u)/2
  have eq : M=35*u+2*t := by dsimp [M,t] at *; omega
  have two : Nat.Coprime 2 t := Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [M,t] at *; omega)
  have half : L=2*M := by dsimp [M]; omega
  exact ⟨2*u,t,by omega,two.mul_left (common eq co),Or.inl (by omega)⟩

private theorem power_two {L k : ℕ} (ch : k=1 ∨ k=2 ∨ k=4 ∨ k=8)
    (eq : L=35*k+4*((L-35*k)/4)) (odd : 2 ∣ k → ¬ 2 ∣ (L-35*k)/4) : possible (L+2) := by
  let t := (L-35*k)/4
  have two : 2 ∣ k → Nat.Coprime 2 t := fun h => Nat.prime_two.coprime_iff_not_dvd.mpr (odd h)
  refine ⟨k,t,by omega,?_,Or.inl (by dsimp [t]; omega)⟩
  rcases ch with rfl|rfl|rfl|rfl
  · exact Nat.coprime_one_left _
  · exact two (by decide)
  · exact (two (by decide)).pow_left 2
  · exact (two (by decide)).pow_left 3

theorem eventual {w : ℕ} (large : 1332 ≤ w) : possible w := by
  let L := w-2
  have form : w=L+2 := by dsimp [L]; omega
  have big : 1330 ≤ L := by dsimp [L]; omega
  rw [form]
  have lim : L%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases r : L%8
  · apply power_two (k:=4) (by decide) <;> omega
  · apply odd_one <;> omega
  · apply power_two (k:=2) (by decide) <;> omega
  · apply power_two (k:=1) (by decide) <;> omega
  · apply power_two (k:=8) (by decide) <;> omega
  · apply odd_one <;> omega
  · exact even_six big r
  · apply power_two (k:=1) (by decide) <;> omega

def test (w : ℕ) : Bool :=
  (List.range (w/35+1)).any (fun k => [4,25].any (fun q =>
    let t := (w-(2+35*k))/q
    decide (0 < k ∧ Nat.Coprime k t ∧ w=2+35*k+q*t)))

theorem test_correct (w : ℕ) : test w=true ↔ possible w := by
  simp only [test,List.any_eq_true,List.mem_range,List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq]
  constructor
  · rintro ⟨k,_,q,h,hk,cop,eq⟩
    rcases h with rfl|rfl
    · exact ⟨k,_,hk,cop,Or.inl eq⟩
    · exact ⟨k,_,hk,cop,Or.inr eq⟩
  · rintro ⟨k,t,hk,cop,h|h⟩
    · refine ⟨k,by omega,4,Or.inl rfl,hk,?_,?_⟩
      · rwa [show (w-(2+35*k))/4=t by omega]
      · omega
    · refine ⟨k,by omega,25,Or.inr rfl,hk,?_,?_⟩
      · rwa [show (w-(2+35*k))/25=t by omega]
      · omega

/-- All unrealized widths, including zero. -/
def missing := (List.range 489).filter (fun w => !(test w))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem bridge : ∀ i : Fin 843, test (489+i.val)=true := by decide

theorem conductor : (¬ possible 488) ∧ ∀ w : ℕ, 489 ≤ w → possible w := by
  constructor
  · rw [←test_correct]; decide
  · intro w hw
    by_cases small : w < 1332
    · apply (test_correct w).mp
      have h := bridge ⟨w-489,by omega⟩
      simpa only [show 489+(w-489)=w by omega] using h
    · exact eventual (by omega)

theorem complement (w : ℕ) : possible w ↔ w∉missing := by
  simp only [missing,List.mem_filter,List.mem_range,Bool.not_eq_true']
  by_cases small : w < 489
  · simp [small,←test_correct]
  · simp [small,conductor.2 w (by omega)]

set_option maxRecDepth 16000 in
theorem positive_missing : (missing.filter (fun w => decide (0 < w))).length=142 := by decide

end TwentyOneWidthArithmetic
