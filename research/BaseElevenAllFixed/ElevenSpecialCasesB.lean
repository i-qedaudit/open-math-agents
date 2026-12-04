import ElevenSpecialBoxes

/-! Generated interval certificates. Each root is checked by the Lean kernel. -/
namespace ElevenSpecialCasesB
open KaprekarBoxCertificate ElevenSpecialBoxes

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def table1_2 : List Trace := [
  .close 0,.close 0,.close 0]
private theorem verified1_2 : bundle (keys (1,2)) table1_2=true :=
  by decide +kernel

private def table1_3 : List Trace := [
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0]
private theorem verified1_3 : bundle (keys (1,3)) table1_3=true :=
  by decide +kernel

private def table1_4 : List Trace := [
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0]
private theorem verified1_4 : bundle (keys (1,4)) table1_4=true :=
  by decide +kernel

private def table1_5 : List Trace := [
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0]
private theorem verified1_5 : bundle (keys (1,5)) table1_5=true :=
  by decide +kernel

private def table1_6 : List Trace := [
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 1,.close 0,.close 0,.close 0,.close 0,.close 2,
  .close 1,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 1,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 1,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.thin 2 (.thin 4 (.close 5)),.close 2,.close 2,.close 2]
private theorem verified1_6 : bundle (keys (1,6)) table1_6=true :=
  by decide +kernel

private def table1_7 : List Trace := [
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 1,.close 0,.close 0,.close 0,.close 0,.close 2,
  .close 1,.close 1,.close 0,.close 0,.close 0,.close 0,
  .close 5,.close 1,.close 1,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 1,.close 1,.close 0,.close 0,
  .close 0,.close 2,.close 1,.close 1,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 1,.close 0,.close 0,
  .close 0,.close 0,.close 1,.close 1,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.thin 1 (.thin 2 (.close 5)),.close 0,
  .close 0,.close 0,.close 1,.close 1,.close 2,.close 2,
  .close 2,.thin 1 (.close 2),.close 2,.thin 1 (.close 2),.thin 1 (.close 2),.close 1,
  .close 1,.close 1]
private theorem verified1_7 : bundle (keys (1,7)) table1_7=true :=
  by decide +kernel

private def table1_8 : List Trace := [
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 1,.close 1,.close 2,.close 5,.close 5,.close 2,
  .close 1,.close 1,.close 1,.close 2,.close 5,.close 5,
  .close 2,.close 1,.close 1,.close 1,.close 0,.close 0,
  .close 0,.close 0,.close 5,.close 1,.close 1,.close 1,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 1,.close 0,.close 0,.close 0,.close 2,.close 1,
  .close 1,.close 2,.close 5,.close 5,.close 2,.close 1,
  .close 1,.close 1,.close 5,.close 5,.close 5,.close 5,
  .close 1,.close 1,.close 1,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 1,.close 0,
  .close 0,.close 5,.close 1,.close 1,.close 0,.close 0,
  .close 5,.close 1,.close 1,.close 1,.close 5,.close 5,
  .close 5,.close 1,.close 1,.close 1,.thin 0 (.close 6),.close 0,
  .thin 0 (.close 5),.thin 1 (.fork (2,6) (.fork (3,6) (.fork (3,7) (.close 11) (.fork (2,8) (.fork (4,7) (.close 13) (.hit 4)) (.fork (4,7) (.close 13) (.hit 3)))) (.close 13)) (.close 2)),.close 0,.close 5,.thin 1 (.close 5),.close 1,
  .close 0,.close 5,.close 1,.close 1,.close 1,.close 0,
  .close 5,.close 1,.close 1,.close 1,.close 6,.close 5,
  .close 5,.thin 1 (.thin 7 (.close 12)),.close 5,.thin 1 (.close 5),.thin 1 (.close 5),.close 1,
  .close 5,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1]
private theorem verified1_8 : bundle (keys (1,8)) table1_8=true :=
  by decide +kernel

private def table1_9 : List Trace := [
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 1,.close 0,.close 0,.close 0,.close 0,.close 2,
  .close 1,.close 1,.close 0,.close 0,.close 0,.close 0,
  .close 2,.close 1,.close 1,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 1,.close 1,.close 1,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 1,.close 1,.close 1,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 1,.thin 0 (.close 1),.close 0,
  .close 0,.close 0,.thin 0 (.close 2),.close 1,.close 1,.thin 0 (.close 1),
  .close 0,.close 0,.close 0,.thin 0 (.close 2),.close 1,.close 1,
  .close 1,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 1,.close 1,.close 1,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 1,.close 0,.close 0,
  .close 0,.close 0,.close 1,.close 1,.thin 0 (.close 1),.close 0,
  .close 0,.thin 0 (.close 5),.close 1,.close 1,.close 1,.close 0,
  .close 0,.close 0,.close 0,.close 1,.close 1,.close 1,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.thin 1 (.close 5),.close 0,.close 0,.close 0,.close 1,
  .close 1,.close 0,.close 0,.close 0,.close 1,.close 1,
  .close 1,.close 0,.close 0,.close 0,.close 1,.close 1,
  .close 1,.close 0,.close 6,.close 5,.close 5,.thin 1 (.close 12),
  .close 5,.thin 1 (.close 5),.thin 1 (.close 5),.close 1,.close 5,.close 1,
  .close 1,.close 1,.close 0,.close 0,.close 1,.close 1,
  .close 1,.close 0,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1]
private theorem verified1_9 : bundle (keys (1,9)) table1_9=true :=
  by decide +kernel

private def table1_10 : List Trace := [
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 1,.thin 0 (.close 1),.thin 0 (.close 2),.thin 0 (.close 8),.thin 0 (.close 9),.close 2,
  .close 1,.close 1,.thin 0 (.close 1),.thin 0 (.close 2),.thin 0 (.close 7),.thin 0 (.close 7),
  .close 2,.close 1,.close 1,.thin 0 (.close 1),.close 0,.close 0,
  .close 0,.close 0,.thin 0 (.close 2),.close 1,.close 1,.close 1,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 1,.close 1,.close 1,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 1,.close 1,
  .close 1,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 0,.thin 0 (.close 1),.close 0,.close 0,
  .close 0,.thin 0 (.close 2),.close 1,.close 1,.thin 0 (.close 2),.thin 0 (.close 8),
  .thin 0 (.close 9),.close 2,.close 1,.close 1,.close 1,.thin 0 (.close 2),
  .thin 0 (.close 7),.thin 0 (.close 7),.close 2,.close 1,.close 1,.close 1,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 1,
  .close 1,.close 1,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.close 1,.close 1,.close 1,.close 0,
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 0,.close 0,.thin 0 (.close 1),.close 0,.close 0,.thin 0 (.thin 8 (.close 9)),
  .close 1,.thin 0 (.close 1),.close 0,.close 0,.thin 0 (.thin 8 (.close 9)),.close 1,
  .close 1,.close 1,.thin 0 (.close 7),.thin 0 (.close 7),.close 8,.close 1,
  .close 1,.close 1,.thin 0 (.close 1),.close 0,.close 0,.thin 0 (.close 4),
  .close 1,.close 1,.close 1,.thin 0 (.close 1),.close 0,.close 0,
  .close 0,.close 0,.close 1,.close 1,.close 1,.close 0,
  .close 0,.thin 0 (.close 6),.close 0,.thin 0 (.close 6),.thin 0 (.thin 1 (.close 9)),.close 0,
  .thin 0 (.close 9),.thin 1 (.fork (2,6) (.fork (4,10) (.fork (2,8) (.fork (3,6) (.fork (2,9) (.close 17) (.fork (3,7) (.close 4) (.close 15))) (.close 13)) (.fork (3,6) (.fork (3,7) (.thin 11 (.thin 19 (.close 21))) (.close 2)) (.close 2))) (.close 4)) (.close 2)),.thin 0 (.close 1),.close 0,.thin 0 (.close 9),.close 1,
  .close 1,.thin 0 (.close 1),.close 0,.thin 0 (.close 7),.close 1,.close 1,
  .close 1,.thin 0 (.close 1),.close 0,.thin 0 (.close 4),.close 1,.close 1,
  .close 1,.thin 0 (.close 1),.thin 0 (.close 1),.close 0,.thin 0 (.close 2),.close 1,
  .close 1,.close 1,.thin 0 (.close 1),.thin 0 (.close 1),.close 6,.close 6,
  .close 6,.thin 1 (.close 12),.thin 16 (.thin 23 (.fork (5,10) (.fork (3,10) (.fork (1,8) (.fork (2,7) (.thin 4 (.thin 10 (.fork (2,9) (.close 7) (.fork (3,8) (.close 2) (.hit 5))))) (.close 2)) (.close 21)) (.close 4)) (.close 2))),.thin 1 (.close 12),.thin 1 (.close 12),.close 1,
  .close 11,.close 1,.close 1,.close 1,.thin 0 (.close 1),.thin 0 (.close 2),
  .close 1,.close 1,.close 1,.thin 0 (.close 1),.close 1,.close 2,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1]
private theorem verified1_10 : bundle (keys (1,10)) table1_10=true :=
  by decide +kernel

theorem row1 (h : ℤ) (lo : 1 < h) (hi : h ≤ 10) :
    ∃ ts, bundle (keys (1,h)) ts=true := by
  interval_cases h
  · exact ⟨_,verified1_2⟩
  · exact ⟨_,verified1_3⟩
  · exact ⟨_,verified1_4⟩
  · exact ⟨_,verified1_5⟩
  · exact ⟨_,verified1_6⟩
  · exact ⟨_,verified1_7⟩
  · exact ⟨_,verified1_8⟩
  · exact ⟨_,verified1_9⟩
  · exact ⟨_,verified1_10⟩

end ElevenSpecialCasesB
