import ElevenSpecialBoxes

/-! Generated interval certificates. Each root is checked by the Lean kernel. -/
namespace ElevenSpecialCasesD
open KaprekarBoxCertificate ElevenSpecialBoxes

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def table4_5 : List Trace := [
  .close 5,.close 0,.close 5]
private theorem verified4_5 : bundle (keys (4,5)) table4_5=true :=
  by decide +kernel

private def table4_6 : List Trace := [
  .close 4,.close 4,.close 4,.close 3,.close 3,.close 3,
  .close 3,.close 2,.close 2,.close 2]
private theorem verified4_6 : bundle (keys (4,6)) table4_6=true :=
  by decide +kernel

private def table4_7 : List Trace := [
  .close 2,.close 0,.close 2,.close 2,.close 0,.close 2,
  .close 2,.close 7,.close 0,.close 5,.close 5,.close 5,
  .close 2,.close 2,.close 2,.close 2,.close 2,.close 2,
  .close 2,.close 2,.close 2,.close 2]
private theorem verified4_7 : bundle (keys (4,7)) table4_7=true :=
  by decide +kernel

private def table4_8 : List Trace := [
  .close 4,.close 0,.close 4,.close 3,.close 0,.close 3,
  .close 3,.close 4,.close 0,.close 4,.close 4,.close 5,
  .close 4,.close 0,.close 4,.close 4,.close 5,.close 4,
  .close 4,.close 4,.close 4,.close 3,.close 3,.close 3,
  .close 3,.close 4,.close 4,.close 4,.close 5,.close 4,
  .thin 1 (.close 6),.thin 1 (.close 5),.thin 1 (.close 5),.close 3,.close 3,.close 3,
  .close 3,.thin 1 (.close 6),.thin 1 (.close 5),.thin 1 (.close 5)]
private theorem verified4_8 : bundle (keys (4,8)) table4_8=true :=
  by decide +kernel

private def table4_9 : List Trace := [
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 3,.close 0,.close 0,.close 0,.close 4,.close 5,
  .close 0,.close 0,.close 0,.close 5,.close 5,.close 5,
  .close 0,.close 0,.close 0,.close 5,.close 5,.close 5,
  .close 0,.thin 4 (.close 6),.thin 4 (.close 5),.thin 4 (.close 5),.close 3,.close 3,
  .close 3,.close 3,.close 4,.close 4,.close 4,.close 5,
  .close 4,.close 0,.close 0,.close 5,.close 5,.close 5,
  .close 0,.thin 1 (.close 6),.thin 1 (.close 5),.thin 1 (.close 5),.thin 1 (.close 3),.thin 1 (.close 3),
  .thin 1 (.close 3),.thin 1 (.close 3),.close 1,.close 1,.close 1,.close 1,
  .close 1,.thin 1 (.close 6),.thin 1 (.close 5),.thin 1 (.close 5),.thin 1 (.close 3),.thin 1 (.close 3),
  .thin 1 (.close 3),.thin 1 (.close 3),.thin 1 (.close 6),.thin 1 (.close 5),.thin 1 (.close 5)]
private theorem verified4_9 : bundle (keys (4,9)) table4_9=true :=
  by decide +kernel

private def table4_10 : List Trace := [
  .close 0,.close 0,.close 0,.close 0,.close 0,.close 0,
  .close 3,.close 0,.close 0,.close 0,.thin 1 (.close 4),.thin 1 (.close 7),
  .close 0,.close 0,.close 0,.thin 1 (.close 19),.thin 1 (.close 7),.thin 1 (.close 7),
  .close 0,.close 0,.close 0,.close 1,.close 1,.close 1,
  .close 0,.close 0,.close 0,.close 0,.close 1,.close 1,
  .close 1,.close 0,.close 0,.thin 4 (.close 6),.thin 4 (.close 6),.thin 4 (.close 6),
  .close 3,.close 3,.close 3,.close 3,.thin 1 (.close 4),.close 4,
  .thin 1 (.close 4),.thin 1 (.close 7),.thin 1 (.close 4),.close 0,.close 0,.thin 1 (.close 19),
  .thin 1 (.close 7),.thin 1 (.close 7),.close 0,.close 0,.close 0,.close 1,
  .close 1,.close 1,.close 0,.close 0,.thin 1 (.close 6),.thin 1 (.close 6),
  .thin 1 (.close 6),.thin 1 (.close 3),.thin 1 (.close 3),.thin 1 (.close 3),.thin 1 (.close 3),.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.thin 1 (.close 6),.thin 1 (.close 6),
  .thin 1 (.close 6),.thin 1 (.close 3),.thin 1 (.close 3),.thin 1 (.close 3),.thin 1 (.close 3),.close 1,
  .close 1,.close 1,.close 1,.close 1,.thin 1 (.close 6),.thin 1 (.close 6),
  .thin 1 (.close 6),.thin 1 (.close 3),.thin 1 (.close 3),.thin 1 (.close 3),.thin 1 (.close 3),.thin 1 (.close 6),
  .thin 1 (.close 6),.thin 1 (.close 6)]
private theorem verified4_10 : bundle (keys (4,10)) table4_10=true :=
  by decide +kernel

theorem row4 (h : ℤ) (lo : 4 < h) (hi : h ≤ 10) :
    ∃ ts, bundle (keys (4,h)) ts=true := by
  interval_cases h
  · exact ⟨_,verified4_5⟩
  · exact ⟨_,verified4_6⟩
  · exact ⟨_,verified4_7⟩
  · exact ⟨_,verified4_8⟩
  · exact ⟨_,verified4_9⟩
  · exact ⟨_,verified4_10⟩

private def table5_6 : List Trace := [
  .close 5,.close 5,.close 5]
private theorem verified5_6 : bundle (keys (5,6)) table5_6=true :=
  by decide +kernel

private def table5_7 : List Trace := [
  .close 2,.close 2,.close 2,.close 2,.close 2,.close 2,
  .close 2,.close 2,.close 2,.close 2]
private theorem verified5_7 : bundle (keys (5,7)) table5_7=true :=
  by decide +kernel

private def table5_8 : List Trace := [
  .close 2,.close 2,.close 2,.close 2,.close 2,.close 2,
  .close 2,.close 4,.close 4,.close 4,.close 5,.close 4,
  .thin 1 (.close 2),.thin 1 (.close 2),.thin 1 (.close 2),.close 2,.close 2,.close 2,
  .close 3,.thin 1 (.close 2),.thin 1 (.close 2),.thin 1 (.close 5)]
private theorem verified5_8 : bundle (keys (5,8)) table5_8=true :=
  by decide +kernel

private def table5_9 : List Trace := [
  .close 2,.close 2,.close 2,.close 2,.close 2,.close 2,
  .close 2,.close 4,.close 4,.close 4,.close 5,.close 4,
  .close 4,.close 4,.close 4,.close 5,.close 4,.close 4,
  .thin 1 (.close 2),.thin 1 (.close 2),.thin 1 (.close 2),.thin 1 (.close 3),.thin 1 (.close 3),.thin 1 (.close 3),
  .thin 1 (.close 3),.close 1,.close 1,.close 1,.close 1,.close 1,
  .thin 1 (.close 6),.thin 1 (.close 5),.thin 1 (.close 5),.thin 1 (.close 3),.thin 1 (.close 3),.thin 1 (.close 3),
  .thin 1 (.close 3),.thin 1 (.close 4),.thin 1 (.close 4),.thin 1 (.close 4)]
private theorem verified5_9 : bundle (keys (5,9)) table5_9=true :=
  by decide +kernel

private def table5_10 : List Trace := [
  .close 2,.close 2,.close 2,.close 2,.close 2,.close 2,
  .close 2,.close 4,.close 4,.close 4,.close 7,.close 4,
  .close 0,.close 0,.close 14,.close 7,.close 7,.close 0,
  .close 2,.close 2,.close 2,.close 2,.close 7,.close 8,
  .close 2,.thin 1 (.close 2),.thin 1 (.close 2),.thin 1 (.close 2),.thin 1 (.close 3),.thin 1 (.close 3),
  .thin 1 (.close 3),.thin 1 (.close 3),.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.thin 1 (.close 6),.thin 1 (.close 6),.thin 1 (.close 6),.thin 1 (.close 3),.thin 1 (.close 3),
  .thin 1 (.close 3),.thin 1 (.close 3),.close 1,.close 1,.close 1,.close 1,
  .close 1,.thin 1 (.close 6),.thin 1 (.close 6),.thin 1 (.close 6),.thin 1 (.close 3),.thin 1 (.close 3),
  .thin 1 (.close 3),.thin 1 (.close 3),.thin 1 (.close 6),.thin 1 (.close 6),.thin 1 (.close 6)]
private theorem verified5_10 : bundle (keys (5,10)) table5_10=true :=
  by decide +kernel

theorem row5 (h : ℤ) (lo : 5 < h) (hi : h ≤ 10) :
    ∃ ts, bundle (keys (5,h)) ts=true := by
  interval_cases h
  · exact ⟨_,verified5_6⟩
  · exact ⟨_,verified5_7⟩
  · exact ⟨_,verified5_8⟩
  · exact ⟨_,verified5_9⟩
  · exact ⟨_,verified5_10⟩

private def table6_7 : List Trace := [
  .close 5,.close 5,.close 5]
private theorem verified6_7 : bundle (keys (6,7)) table6_7=true :=
  by decide +kernel

private def table6_8 : List Trace := [
  .close 1,.close 1,.close 1,.close 3,.close 3,.close 3,
  .close 3,.close 1,.close 1,.close 1]
private theorem verified6_8 : bundle (keys (6,8)) table6_8=true :=
  by decide +kernel

private def table6_9 : List Trace := [
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1]
private theorem verified6_9 : bundle (keys (6,9)) table6_9=true :=
  by decide +kernel

private def table6_10 : List Trace := [
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1]
private theorem verified6_10 : bundle (keys (6,10)) table6_10=true :=
  by decide +kernel

theorem row6 (h : ℤ) (lo : 6 < h) (hi : h ≤ 10) :
    ∃ ts, bundle (keys (6,h)) ts=true := by
  interval_cases h
  · exact ⟨_,verified6_7⟩
  · exact ⟨_,verified6_8⟩
  · exact ⟨_,verified6_9⟩
  · exact ⟨_,verified6_10⟩

private def table7_8 : List Trace := [
  .close 5,.close 5,.close 5]
private theorem verified7_8 : bundle (keys (7,8)) table7_8=true :=
  by decide +kernel

private def table7_9 : List Trace := [
  .close 1,.close 1,.close 1,.close 3,.close 3,.close 3,
  .close 3,.close 1,.close 1,.close 1]
private theorem verified7_9 : bundle (keys (7,9)) table7_9=true :=
  by decide +kernel

private def table7_10 : List Trace := [
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1,.close 1,.close 1,
  .close 1,.close 1,.close 1,.close 1]
private theorem verified7_10 : bundle (keys (7,10)) table7_10=true :=
  by decide +kernel

theorem row7 (h : ℤ) (lo : 7 < h) (hi : h ≤ 10) :
    ∃ ts, bundle (keys (7,h)) ts=true := by
  interval_cases h
  · exact ⟨_,verified7_8⟩
  · exact ⟨_,verified7_9⟩
  · exact ⟨_,verified7_10⟩

private def table8_9 : List Trace := [
  .close 5,.close 5,.close 5]
private theorem verified8_9 : bundle (keys (8,9)) table8_9=true :=
  by decide +kernel

private def table8_10 : List Trace := [
  .close 1,.close 1,.close 1,.close 3,.close 3,.close 3,
  .close 3,.close 1,.close 1,.close 1]
private theorem verified8_10 : bundle (keys (8,10)) table8_10=true :=
  by decide +kernel

theorem row8 (h : ℤ) (lo : 8 < h) (hi : h ≤ 10) :
    ∃ ts, bundle (keys (8,h)) ts=true := by
  interval_cases h
  · exact ⟨_,verified8_9⟩
  · exact ⟨_,verified8_10⟩

private def table9_10 : List Trace := [
  .close 6,.close 6,.close 6]
private theorem verified9_10 : bundle (keys (9,10)) table9_10=true :=
  by decide +kernel

theorem row9 (h : ℤ) (lo : 9 < h) (hi : h ≤ 10) :
    ∃ ts, bundle (keys (9,h)) ts=true := by
  interval_cases h
  · exact ⟨_,verified9_10⟩

end ElevenSpecialCasesD
