import research.GaoDepth20.Block0
import research.GaoDepth20.Block1
import research.GaoDepth20.Block2
import research.GaoDepth20.Block3
import research.GaoDepth20.Block4
import research.GaoDepth20.Block5
import research.GaoDepth20.Block6
import research.GaoClockDensity

/-!
# A quantitative lower bound for Gao's ordinary Collatz clock

The independent residue counts in the imported blocks certify 421643
accelerated matches among 1048576 classes. The transfer theorem gives
the same lower bound on the natural density of the ordinary logarithmic
clock. The count agrees with entry 20 of https://oeis.org/A398792 .
-/

namespace GaoFiniteCertificate
open CollatzNeighbors

set_option Elab.async false

private theorem combine {t a b : ℕ} {l c l₀ c₀ l₁ c₁ : ℕ × ℕ}
    (hl₀ : update 0 l=l₀) (hc₀ : update 0 c=c₀)
    (hl₁ : update 1 l=l₁) (hc₁ : update 1 c=c₁)
    (h₀ : treeCount t l₀ c₀ l₀=a) (h₁ : treeCount t l₁ c₁ l₁=b) :
    treeCount (t+1) l c l=a+b := by
  rw [tree_split,hl₀,hc₀,hl₁,hc₁,h₀,h₁]

private theorem entries_2 : treeCount 16 (1,2) (0,0) (1,2) = 7958 :=
  combine (t:=15) (a:=402) (b:=7556) (l:=(1,2)) (c:=(0,0)) (l₀:=(2,3)) (c₀:=(0,0)) (l₁:=(5,2)) (c₁:=(2,1))
    rfl rfl rfl rfl entries_0 entries_1

private theorem entries_5 : treeCount 16 (17,3) (2,1) (17,3) = 6487 :=
  combine (t:=15) (a:=947) (b:=5540) (l:=(17,3)) (c:=(2,1)) (l₀:=(26,4)) (c₀:=(1,1)) (l₁:=(22,3)) (c₁:=(8,2))
    rfl rfl rfl rfl entries_3 entries_4

private theorem entries_6 : treeCount 17 (2,2) (0,0) (2,2) = 14445 :=
  combine (t:=16) (a:=7958) (b:=6487) (l:=(2,2)) (c:=(0,0)) (l₀:=(1,2)) (c₀:=(0,0)) (l₁:=(17,3)) (c₁:=(2,1))
    rfl rfl rfl rfl entries_2 entries_5

private theorem entries_8 : treeCount 18 (1,1) (0,0) (1,1) = 145517 :=
  combine (t:=17) (a:=14445) (b:=131072) (l:=(1,1)) (c:=(0,0)) (l₀:=(2,2)) (c₀:=(0,0)) (l₁:=(2,1)) (c₁:=(2,1))
    rfl rfl rfl rfl entries_6 entries_7

private theorem entries_12 : treeCount 16 (20,3) (2,1) (20,3) = 6882 :=
  combine (t:=15) (a:=3829) (b:=3053) (l:=(20,3)) (c:=(2,1)) (l₀:=(10,3)) (c₀:=(1,1)) (l₁:=(71,4)) (c₁:=(8,2))
    rfl rfl rfl rfl entries_10 entries_11

private theorem entries_13 : treeCount 17 (4,2) (1,1) (4,2) = 72418 :=
  combine (t:=16) (a:=65536) (b:=6882) (l:=(4,2)) (c:=(1,1)) (l₀:=(2,2)) (c₀:=(2,2)) (l₁:=(20,3)) (c₁:=(2,1))
    rfl rfl rfl rfl entries_9 entries_12

private theorem entries_16 : treeCount 16 (13,3) (4,2) (13,3) = 36028 :=
  combine (t:=15) (a:=3260) (b:=32768) (l:=(13,3)) (c:=(4,2)) (l₀:=(20,4)) (c₀:=(2,2)) (l₁:=(20,3)) (c₁:=(20,3))
    rfl rfl rfl rfl entries_14 entries_15

private theorem entries_19 : treeCount 16 (80,4) (26,3) (80,4) = 35602 :=
  combine (t:=15) (a:=17917) (b:=17685) (l:=(80,4)) (c:=(26,3)) (l₀:=(40,4)) (c₀:=(13,3)) (l₁:=(242,5)) (c₁:=(80,4))
    rfl rfl rfl rfl entries_17 entries_18

private theorem entries_20 : treeCount 17 (26,3) (8,2) (26,3) = 71630 :=
  combine (t:=16) (a:=36028) (b:=35602) (l:=(26,3)) (c:=(8,2)) (l₀:=(13,3)) (c₀:=(4,2)) (l₁:=(80,4)) (c₁:=(26,3))
    rfl rfl rfl rfl entries_16 entries_19

private theorem entries_21 : treeCount 18 (8,2) (2,1) (8,2) = 144048 :=
  combine (t:=17) (a:=72418) (b:=71630) (l:=(8,2)) (c:=(2,1)) (l₀:=(4,2)) (c₀:=(1,1)) (l₁:=(26,3)) (c₁:=(8,2))
    rfl rfl rfl rfl entries_13 entries_20

private theorem entries_22 : treeCount 19 (2,1) (0,0) (2,1) = 289565 :=
  combine (t:=18) (a:=145517) (b:=144048) (l:=(2,1)) (c:=(0,0)) (l₀:=(1,1)) (c₀:=(0,0)) (l₁:=(8,2)) (c₁:=(2,1))
    rfl rfl rfl rfl entries_8 entries_21

private theorem entries_25 : treeCount 16 (2,2) (1,2) (2,2) = 25241 :=
  combine (t:=15) (a:=7556) (b:=17685) (l:=(2,2)) (c:=(1,2)) (l₀:=(1,2)) (c₀:=(2,3)) (l₁:=(17,3)) (c₁:=(5,2))
    rfl rfl rfl rfl entries_23 entries_24

private theorem entries_28 : treeCount 16 (2,1) (17,3) (2,1) = 6487 :=
  combine (t:=15) (a:=947) (b:=5540) (l:=(2,1)) (c:=(17,3)) (l₀:=(1,1)) (c₀:=(26,4)) (l₁:=(8,2)) (c₁:=(22,3))
    rfl rfl rfl rfl entries_26 entries_27

private theorem entries_29 : treeCount 17 (1,1) (2,2) (1,1) = 31728 :=
  combine (t:=16) (a:=25241) (b:=6487) (l:=(1,1)) (c:=(2,2)) (l₀:=(2,2)) (c₀:=(1,2)) (l₁:=(2,1)) (c₁:=(17,3))
    rfl rfl rfl rfl entries_25 entries_28

private theorem entries_32 : treeCount 16 (4,2) (1,1) (4,2) = 36028 :=
  combine (t:=15) (a:=32768) (b:=3260) (l:=(4,2)) (c:=(1,1)) (l₀:=(2,2)) (c₀:=(2,2)) (l₁:=(20,3)) (c₁:=(2,1))
    rfl rfl rfl rfl entries_30 entries_31

private theorem entries_35 : treeCount 16 (26,3) (8,2) (26,3) = 35602 :=
  combine (t:=15) (a:=17917) (b:=17685) (l:=(26,3)) (c:=(8,2)) (l₀:=(13,3)) (c₀:=(4,2)) (l₁:=(80,4)) (c₁:=(26,3))
    rfl rfl rfl rfl entries_33 entries_34

private theorem entries_36 : treeCount 17 (8,2) (2,1) (8,2) = 71630 :=
  combine (t:=16) (a:=36028) (b:=35602) (l:=(8,2)) (c:=(2,1)) (l₀:=(4,2)) (c₀:=(1,1)) (l₁:=(26,3)) (c₁:=(8,2))
    rfl rfl rfl rfl entries_32 entries_35

private theorem entries_37 : treeCount 18 (2,1) (1,1) (2,1) = 103358 :=
  combine (t:=17) (a:=31728) (b:=71630) (l:=(2,1)) (c:=(1,1)) (l₀:=(1,1)) (c₀:=(2,2)) (l₁:=(8,2)) (c₁:=(2,1))
    rfl rfl rfl rfl entries_29 entries_36

private theorem entries_40 : treeCount 16 (1,1) (2,2) (1,1) = 15503 :=
  combine (t:=15) (a:=12450) (b:=3053) (l:=(1,1)) (c:=(2,2)) (l₀:=(2,2)) (c₀:=(1,2)) (l₁:=(2,1)) (c₁:=(17,3))
    rfl rfl rfl rfl entries_38 entries_39

private theorem entries_43 : treeCount 16 (8,2) (20,3) (8,2) = 8530 :=
  combine (t:=15) (a:=5540) (b:=2990) (l:=(8,2)) (c:=(20,3)) (l₀:=(4,2)) (c₀:=(10,3)) (l₁:=(26,3)) (c₁:=(71,4))
    rfl rfl rfl rfl entries_41 entries_42

private theorem entries_44 : treeCount 17 (2,1) (4,2) (2,1) = 24033 :=
  combine (t:=16) (a:=15503) (b:=8530) (l:=(2,1)) (c:=(4,2)) (l₀:=(1,1)) (c₀:=(2,2)) (l₁:=(8,2)) (c₁:=(20,3))
    rfl rfl rfl rfl entries_40 entries_43

private theorem entries_47 : treeCount 16 (2,1) (13,3) (2,1) = 4375 :=
  combine (t:=15) (a:=366) (b:=4009) (l:=(2,1)) (c:=(13,3)) (l₀:=(1,1)) (c₀:=(20,4)) (l₁:=(8,2)) (c₁:=(20,3))
    rfl rfl rfl rfl entries_45 entries_46

private theorem entries_50 : treeCount 16 (1,0) (80,4) (1,0) = 312 :=
  combine (t:=15) (a:=261) (b:=51) (l:=(1,0)) (c:=(80,4)) (l₀:=(2,1)) (c₀:=(40,4)) (l₁:=(1,0)) (c₁:=(242,5))
    rfl rfl rfl rfl entries_48 entries_49

private theorem entries_51 : treeCount 17 (1,0) (26,3) (1,0) = 4687 :=
  combine (t:=16) (a:=4375) (b:=312) (l:=(1,0)) (c:=(26,3)) (l₀:=(2,1)) (c₀:=(13,3)) (l₁:=(1,0)) (c₁:=(80,4))
    rfl rfl rfl rfl entries_47 entries_50

private theorem entries_52 : treeCount 18 (1,0) (8,2) (1,0) = 28720 :=
  combine (t:=17) (a:=24033) (b:=4687) (l:=(1,0)) (c:=(8,2)) (l₀:=(2,1)) (c₀:=(4,2)) (l₁:=(1,0)) (c₁:=(26,3))
    rfl rfl rfl rfl entries_44 entries_51

private theorem entries_53 : treeCount 19 (1,0) (2,1) (1,0) = 132078 :=
  combine (t:=18) (a:=103358) (b:=28720) (l:=(1,0)) (c:=(2,1)) (l₀:=(2,1)) (c₀:=(1,1)) (l₁:=(1,0)) (c₁:=(8,2))
    rfl rfl rfl rfl entries_37 entries_52

theorem twenty : treeCount 20 (1,0) (0,0) (1,0) = 421643 :=
  combine (t:=19) (a:=289565) (b:=132078) (l:=(1,0)) (c:=(0,0)) (l₀:=(2,1)) (c₀:=(0,0)) (l₁:=(1,0)) (c₁:=(2,1))
    rfl rfl rfl rfl entries_22 entries_53

theorem certified_density : (421643:ℝ)/1048576 ≤ GaoClock.limitingDensity := by
  have h := GaoClock.accelerated_density_bound 20
  rw [← GaoClock.tree_accelerated_count,twenty] at h
  norm_num at h ⊢
  exact h

theorem above_two_fifths : (2:ℝ)/5 < GaoClock.limitingDensity :=
  lt_of_lt_of_le (by norm_num) certified_density

end GaoFiniteCertificate
