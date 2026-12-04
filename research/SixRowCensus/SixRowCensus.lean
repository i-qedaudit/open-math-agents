import SixFoldDistribution
import SixFoldSteady
import SixFoldOddLaw
import SixFoldEvenLaw

/-! All black-square multiplicities of six-row optimal pictures for widths zero or three modulo four. -/
namespace SixRowCensus
open SixFoldStats SixFoldLayers SixFoldTrends SixFoldSymmetry SixFoldTable SixFoldDistribution
open CrosswordRigidity SixUpper FerlandBounds


theorem odd_distribution (k : ℕ) : Distribution (23+4*k) (53+10*k) (12+3*k) k SixFoldOddLaw.base SixFoldOddLaw.slope := by
  have dim : width true (11+2*k)=23+4*k := by unfold width; simp; omega
  have best : IsGreatest (scores 6 (width true (11+2*k))) (53+10*k) := by
    rw [dim]
    have h := SixRowCrosswords.from_twenty_one (n:=23+4*k) (by omega)
    rwa [show 23+4*k+6*((23+4*k-1)/4)=53+10*k by omega] at h
  exact dim ▸ from_weight best (SixFoldOddLaw.score k) (SixFoldOddLaw.histogram k)

theorem odd_count (k : ℕ) : Nat.card (winners 6 (23+4*k))=3362+1080*k := by
  rw [(odd_distribution k).pictures,SixFoldOddLaw.totals.1,SixFoldOddLaw.totals.2,Nat.mul_comm]

theorem odd_spectrum (k v : ℕ) : (∃ g ∈ winners 6 (23+4*k),blackSquares g=v) ↔
    ∃ j<12,v=24+6*k+2*j := by
  have positive : ∀ c ∈ SixFoldOddLaw.base,0<c := by decide
  rw [support (odd_distribution k) positive (by decide)]
  change (∃ j<12,_) ↔ _
  constructor <;> rintro ⟨j,hj,e⟩ <;> exact ⟨j,hj,by omega⟩

theorem even_distribution (k : ℕ) : Distribution (32+4*k) (74+10*k) (18+3*k) k SixFoldEvenLaw.base SixFoldEvenLaw.slope := by
  have dim : width false (16+2*k)=32+4*k := by unfold width; simp; omega
  have best : IsGreatest (scores 6 (width false (16+2*k))) (74+10*k) := by
    rw [dim]
    have h := SixRowCrosswords.from_twenty_one (n:=32+4*k) (by omega)
    rwa [show 32+4*k+6*((32+4*k-1)/4)=74+10*k by omega] at h
  exact dim ▸ from_weight best (SixFoldEvenLaw.score k) (SixFoldEvenLaw.histogram k)

theorem even_count (k : ℕ) : Nat.card (winners 6 (32+4*k))=24730+5400*k := by
  rw [(even_distribution k).pictures,SixFoldEvenLaw.totals.1,SixFoldEvenLaw.totals.2,Nat.mul_comm]

theorem even_spectrum (k v : ℕ) : (∃ g ∈ winners 6 (32+4*k),blackSquares g=v) ↔
    ∃ j<14,v=36+6*k+2*j := by
  have positive : ∀ c ∈ SixFoldEvenLaw.base,0<c := by decide
  rw [support (even_distribution k) positive (by decide)]
  change (∃ j<14,_) ↔ _
  constructor <;> rintro ⟨j,hj,e⟩ <;> exact ⟨j,hj,by omega⟩

theorem width3 : Distribution 3 9 0 0 [1] [] := by
  have best : IsGreatest (scores 6 (width true 1)) 9 := SixRowCrosswords.exact_six_rows (n:=3) (by decide)
  exact from_literal best SixFoldOddLaw.width3

theorem width4 : Distribution 4 10 0 0 [1, 2, 2, 2] [] := by
  have best : IsGreatest (scores 6 (width false 2)) 10 := SixRowCrosswords.exact_six_rows (n:=4) (by decide)
  exact from_literal best SixFoldEvenLaw.width4

theorem width7 : Distribution 7 15 1 0 [1] [] := by
  have best : IsGreatest (scores 6 (width true 3)) 15 := SixRowCrosswords.exact_six_rows (n:=7) (by decide)
  exact from_literal best SixFoldOddLaw.width7

theorem width8 : Distribution 8 18 2 0 [2, 4, 2, 2] [] := by
  have best : IsGreatest (scores 6 (width false 4)) 18 := SixRowCrosswords.exact_six_rows (n:=8) (by decide)
  exact from_literal best SixFoldEvenLaw.width8

theorem width11 : Distribution 11 23 3 0 [6, 12, 28, 52, 70, 76, 72, 60, 42, 26, 12, 4] [] := by
  have best : IsGreatest (scores 6 (width true 5)) 23 := SixRowCrosswords.exact_six_rows (n:=11) (by decide)
  exact from_literal best SixFoldOddLaw.width11

theorem width12 : Distribution 12 28 5 0 [4, 6, 4, 4] [] := by
  have best : IsGreatest (scores 6 (width false 6)) 28 := SixRowCrosswords.exact_six_rows (n:=12) (by decide)
  exact from_literal best SixFoldEvenLaw.width12

theorem width15 : Distribution 15 33 6 0 [6, 24, 64, 128, 194, 236, 230, 188, 126, 66, 26, 8] [] := by
  have best : IsGreatest (scores 6 (width true 7)) 33 := SixRowCrosswords.exact_six_rows (n:=15) (by decide)
  exact from_literal best SixFoldOddLaw.width15

theorem width16 : Distribution 16 36 7 0 [4, 6, 4, 4] [] := by
  have best : IsGreatest (scores 6 (width false 8)) 36 := SixRowCrosswords.exact_six_rows (n:=16) (by decide)
  exact from_literal best SixFoldEvenLaw.width16

theorem width19 : Distribution 19 43 9 0 [8, 36, 104, 214, 336, 418, 418, 346, 230, 122, 46, 12] [] := by
  have best : IsGreatest (scores 6 (width true 9)) 43 := SixRowCrosswords.exact_six_rows (n:=19) (by decide)
  exact from_literal best SixFoldOddLaw.width19

theorem width20 : Distribution 20 46 10 0 [8, 12, 8, 8] [] := by
  have best : IsGreatest (scores 6 (width false 10)) 46 := SixRowCrosswords.exact_six_rows (n:=20) (by decide)
  exact from_literal best SixFoldEvenLaw.width20

theorem width24 : Distribution 24 54 12 0 [18, 72, 228, 576, 1134, 1802, 2328, 2480, 2190, 1600, 942, 434, 142, 28] [] := by
  have best : IsGreatest (scores 6 (width false 12)) 54 := SixRowCrosswords.exact_six_rows (n:=24) (by decide)
  exact from_literal best SixFoldEvenLaw.width24

theorem width28 : Distribution 28 64 15 0 [28, 100, 304, 778, 1546, 2486, 3242, 3476, 3076, 2240, 1308, 592, 190, 36] [] := by
  have best : IsGreatest (scores 6 (width false 14)) 64 := SixRowCrosswords.exact_six_rows (n:=28) (by decide)
  exact from_literal best SixFoldEvenLaw.width28

structure Profile where
  clues : ℕ
  minimumPairs : ℕ
  parameter : ℕ
  base : Histogram
  slope : Histogram

def initial (n : ℕ) : Profile := match n with
  | 3 => ⟨9,0,0,[1],[]⟩
  | 4 => ⟨10,0,0,[1, 2, 2, 2],[]⟩
  | 5 => ⟨11,0,0,[1, 2, 5, 6, 4, 2, 2],[]⟩
  | 6 => ⟨12,0,0,[1, 2, 5, 10, 10, 8, 6, 4, 2],[]⟩
  | 7 => ⟨15,1,0,[1],[]⟩
  | 8 => ⟨18,2,0,[2, 4, 2, 2],[]⟩
  | 9 => ⟨21,3,0,[2, 4, 6, 6, 6, 2, 2],[]⟩
  | 10 => ⟨22,3,0,[2, 4, 10, 16, 18, 18, 14, 8, 4],[]⟩
  | 11 => ⟨23,3,0,[6, 12, 28, 52, 70, 76, 72, 60, 42, 26, 12, 4],[]⟩
  | 12 => ⟨28,5,0,[4, 6, 4, 4],[]⟩
  | 13 => ⟨31,6,0,[2, 4, 8, 8, 8, 4, 2],[]⟩
  | 14 => ⟨32,6,0,[2, 8, 20, 32, 38, 34, 24, 10, 4],[]⟩
  | 15 => ⟨33,6,0,[6, 24, 64, 128, 194, 236, 230, 188, 126, 66, 26, 8],[]⟩
  | 16 => ⟨36,7,0,[4, 6, 4, 4],[]⟩
  | 17 => ⟨41,9,0,[2, 4, 8, 8, 8, 4, 2],[]⟩
  | 18 => ⟨42,9,0,[2, 8, 20, 32, 40, 36, 26, 12, 4],[]⟩
  | 19 => ⟨43,9,0,[8, 36, 104, 214, 336, 418, 418, 346, 230, 122, 46, 12],[]⟩
  | 20 => ⟨46,10,0,[8, 12, 8, 8],[]⟩
  | 22 => ⟨52,12,0,[2, 8, 20, 32, 40, 36, 26, 12, 4],[]⟩
  | 24 => ⟨54,12,0,[18, 72, 228, 576, 1134, 1802, 2328, 2480, 2190, 1600, 942, 434, 142, 28],[]⟩
  | 26 => ⟨62,15,0,[2, 8, 20, 32, 40, 36, 26, 12, 4],[]⟩
  | 28 => ⟨64,15,0,[28, 100, 304, 778, 1546, 2486, 3242, 3476, 3076, 2240, 1308, 592, 190, 36],[]⟩
  | _ => ⟨0,0,0,[],[]⟩
def profile (n : ℕ) : Profile :=
  if n%4=0 ∧ 32 ≤ n then
    let k := (n-32)/4
    ⟨74+10*k,18+3*k,k,SixFoldEvenLaw.base,SixFoldEvenLaw.slope⟩
  else if n%4=3 ∧ 23 ≤ n then
    let k := (n-23)/4
    ⟨53+10*k,12+3*k,k,SixFoldOddLaw.base,SixFoldOddLaw.slope⟩
  else if n%4=1 ∧ 21 ≤ n then
    let k := (n-21)/4
    ⟨51+10*k,12+3*k,k,SixFoldSteady.oddBase,[]⟩
  else if n%4=2 ∧ 30 ≤ n then
    let k := (n-30)/4
    ⟨72+10*k,18+3*k,k,SixFoldSteady.evenBase,[]⟩
  else initial n

def Profile.Correct (z : Profile) (n : ℕ) := Distribution n z.clues z.minimumPairs z.parameter z.base z.slope

set_option maxRecDepth 100000 in
theorem initial_values : ∀ n : Fin 32, 3 ≤ n.val → n.val ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 28] → (initial n.val).Correct n.val := by
  intro n low eligible
  fin_cases n
  · exact False.elim ((by decide : ¬3 ≤ 0) low)
  · exact False.elim ((by decide : ¬3 ≤ 1) low)
  · exact False.elim ((by decide : ¬3 ≤ 2) low)
  · exact width3
  · exact width4
  · change Distribution 5 11 0 0 [1, 2, 5, 6, 4, 2, 2] []
    have best : IsGreatest (scores 6 (width true 2)) 11 := SixRowCrosswords.exact_six_rows (n:=5) (by decide)
    apply from_literal best
    change entry (level true 2) 0=_
    rw [SixFoldOddLayers.level2]
    decide +kernel
  · change Distribution 6 12 0 0 [1, 2, 5, 10, 10, 8, 6, 4, 2] []
    have best : IsGreatest (scores 6 (width false 3)) 12 := SixRowCrosswords.exact_six_rows (n:=6) (by decide)
    apply from_literal best
    change entry (level false 3) 0=_
    rw [SixFoldEvenLayers.level3]
    decide +kernel
  · exact width7
  · exact width8
  · change Distribution 9 21 3 0 [2, 4, 6, 6, 6, 2, 2] []
    have best : IsGreatest (scores 6 (width true 4)) 21 := SixRowCrosswords.exact_six_rows (n:=9) (by decide)
    apply from_literal best
    change entry (level true 4) 0=_
    rw [SixFoldOddLayers.level4]
    decide +kernel
  · change Distribution 10 22 3 0 [2, 4, 10, 16, 18, 18, 14, 8, 4] []
    have best : IsGreatest (scores 6 (width false 5)) 22 := SixRowCrosswords.exact_six_rows (n:=10) (by decide)
    apply from_literal best
    change entry (level false 5) 0=_
    rw [SixFoldEvenLayers.level5]
    decide +kernel
  · exact width11
  · exact width12
  · change Distribution 13 31 6 0 [2, 4, 8, 8, 8, 4, 2] []
    have best : IsGreatest (scores 6 (width true 6)) 31 := SixRowCrosswords.exact_six_rows (n:=13) (by decide)
    apply from_literal best
    change entry (level true 6) 0=_
    rw [SixFoldOddLayers.level6]
    decide +kernel
  · change Distribution 14 32 6 0 [2, 8, 20, 32, 38, 34, 24, 10, 4] []
    have best : IsGreatest (scores 6 (width false 7)) 32 := SixRowCrosswords.exact_six_rows (n:=14) (by decide)
    apply from_literal best
    change entry (level false 7) 0=_
    rw [SixFoldEvenLayers.level7]
    decide +kernel
  · exact width15
  · exact width16
  · change Distribution 17 41 9 0 [2, 4, 8, 8, 8, 4, 2] []
    have best : IsGreatest (scores 6 (width true 8)) 41 := SixRowCrosswords.exact_six_rows (n:=17) (by decide)
    apply from_literal best
    change entry (level true 8) 0=_
    rw [SixFoldOddLayers.level8]
    decide +kernel
  · change Distribution 18 42 9 0 [2, 8, 20, 32, 40, 36, 26, 12, 4] []
    have best : IsGreatest (scores 6 (width false 9)) 42 := SixRowCrosswords.exact_six_rows (n:=18) (by decide)
    apply from_literal best
    change entry (level false 9) 0=_
    rw [SixFoldEvenLayers.level9]
    decide +kernel
  · exact width19
  · exact width20
  · exact False.elim ((by decide : ¬(21 : ℕ) ∈ [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,26,28]) eligible)
  · change Distribution 22 52 12 0 [2, 8, 20, 32, 40, 36, 26, 12, 4] []
    have best : IsGreatest (scores 6 (width false 11)) 52 := SixRowCrosswords.exact_six_rows (n:=22) (by decide)
    apply from_literal best
    change entry (level false 11) 0=_
    rw [SixFoldEvenLayers.level11]
    decide +kernel
  · exact False.elim ((by decide : ¬(23 : ℕ) ∈ [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,26,28]) eligible)
  · exact width24
  · exact False.elim ((by decide : ¬(25 : ℕ) ∈ [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,26,28]) eligible)
  · change Distribution 26 62 15 0 [2, 8, 20, 32, 40, 36, 26, 12, 4] []
    have best : IsGreatest (scores 6 (width false 13)) 62 := SixRowCrosswords.exact_six_rows (n:=26) (by decide)
    apply from_literal best
    change entry (level false 13) 0=_
    rw [SixFoldEvenLayers.level13]
    decide +kernel
  · exact False.elim ((by decide : ¬(27 : ℕ) ∈ [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,26,28]) eligible)
  · exact width28
  · exact False.elim ((by decide : ¬(29 : ℕ) ∈ [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,26,28]) eligible)
  · exact False.elim ((by decide : ¬(30 : ℕ) ∈ [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,26,28]) eligible)
  · exact False.elim ((by decide : ¬(31 : ℕ) ∈ [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,26,28]) eligible)

theorem every_width (n : ℕ) (hn : 3 ≤ n) : (profile n).Correct n := by
  unfold profile
  split_ifs with a b c d
  · obtain ⟨k,rfl⟩ : ∃ k,n=32+4*k := ⟨(n-32)/4,by omega⟩
    simp only [show (32+4*k-32)/4=k by omega]
    exact even_distribution k
  · obtain ⟨k,rfl⟩ : ∃ k,n=23+4*k := ⟨(n-23)/4,by omega⟩
    simp only [show (23+4*k-23)/4=k by omega]
    exact odd_distribution k
  · obtain ⟨k,rfl⟩ : ∃ k,n=21+4*k := ⟨(n-21)/4,by omega⟩
    simp only [show (21+4*k-21)/4=k by omega]
    exact SixFoldSteady.odd_family k
  · obtain ⟨k,rfl⟩ : ∃ k,n=30+4*k := ⟨(n-30)/4,by omega⟩
    simp only [show (30+4*k-30)/4=k by omega]
    exact SixFoldSteady.even_family k
  · have bound : n<32 := by omega
    apply initial_values ⟨n,bound⟩ hn
    change n ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24, 26, 28]
    simp only [List.mem_cons,List.mem_nil_iff,or_false]
    omega

theorem profile_positive (n : ℕ) : (∀ c ∈ (profile n).base,0<c) ∧ (profile n).slope.length ≤ (profile n).base.length := by
  unfold profile
  split_ifs <;> first | (dsimp only; decide) | (unfold initial; split <;> decide)

theorem black_squares (n v : ℕ) (hn : 3 ≤ n) :
    (∃ g ∈ winners 6 n,blackSquares g=v) ↔ ∃ j<(profile n).base.length,v=2*((profile n).minimumPairs+j) :=
  support (every_width n hn) (profile_positive n).1 (profile_positive n).2 v

theorem multiplicity (n v : ℕ) (hn : 3 ≤ n) :
    Nat.card {g : Picture 6 n // g ∈ winners 6 n ∧ blackSquares g=v}=
      if v%2=0 then slide (profile n).minimumPairs
        (fun i => coefficient (profile n).base i+(profile n).parameter*coefficient (profile n).slope i) (v/2) else 0 := by
  classical
  split_ifs with even
  · have eq : v=2*(v/2) := by omega
    conv_lhs => rw [eq]
    exact (every_width n hn).buckets _
  · have : IsEmpty {g : Picture 6 n // g ∈ winners 6 n ∧ blackSquares g=v} := ⟨by
      rintro ⟨g,win,ink⟩
      obtain ⟨j,eq⟩ := (every_width n hn).even g win
      omega⟩
    exact Nat.card_of_isEmpty

end SixRowCensus
