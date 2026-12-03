import SixOrbits
import SixCase00
import SixCase01
import SixCase02
import SixCase03
import SixCase04
import SixCase05
import SixCase06
import SixCase07
import SixCase08
import SixCase09
import SixCase10
import SixCase11
import SixCase12
import SixCase13
import SixLocal0
import SixLocal1
import SixLocal2
import SixLocal3
import SixLocal4
import SixLocal5
import SixLocal6

/-! Completeness of the Kay--Downes-Ward base-six catalogue at all widths. -/
namespace SixDynamics
open SixCertificate

theorem escape (s : State) (high : Bool) (mode : s.1∈offsets) (val : Valid s)
    (b : 0 ≤ (bound high).eval s.2) : ¬ BadPath high s.2 13 s := by
  obtain ⟨d,p⟩ := s
  change d∈offsets at mode
  have hp := coordinates_of_valid val
  have init : Holds p (bound high::hist d vars) := holds_cons.mpr ⟨b,val⟩
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at mode
  rcases mode with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases high
    · exact SixCase00.case00 p hp init
    · exact SixCase01.case01 p hp init
  · cases high
    · exact SixCase02.case02 p hp init
    · exact SixCase03.case03 p hp init
  · cases high
    · exact SixCase04.case04 p hp init
    · exact SixCase05.case05 p hp init
  · cases high
    · exact SixCase06.case06 p hp init
    · exact SixCase07.case07 p hp init
  · cases high
    · exact SixCase08.case08 p hp init
    · exact SixCase09.case09 p hp init
  · cases high
    · exact SixCase10.case10 p hp init
    · exact SixCase11.case11 p hp init
  · cases high
    · exact SixCase12.case12 p hp init
    · exact SixCase13.case13 p hp init

theorem zero_bound (s t : State) (mode : s.1∈offsets) (val : Valid s) (nx : next s=some t) :
    t.2.q ≤ max 1 s.2.q := by
  obtain ⟨d,p⟩ := s
  change d∈offsets at mode
  have hp := coordinates_of_valid val
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at mode
  rcases mode with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SixLocal0.zeroBound p t hp val nx
  · exact SixLocal1.zeroBound p t hp val nx
  · exact SixLocal2.zeroBound p t hp val nx
  · exact SixLocal3.zeroBound p t hp val nx
  · exact SixLocal4.zeroBound p t hp val nx
  · exact SixLocal5.zeroBound p t hp val nx
  · exact SixLocal6.zeroBound p t hp val nx

theorem listed_closed (s t : State) (mode : s.1∈offsets) (val : Valid s) (h : Listed s) (nx : next s=some t) :
    Listed t := by
  obtain ⟨d,p⟩ := s
  change d∈offsets at mode
  have hp := coordinates_of_valid val
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at mode
  rcases mode with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨u,hx,hu⟩ := SixLocal0.closed p hp h
    rw [nx] at hx
    exact (Option.some.inj hx).symm ▸ hu
  · obtain ⟨u,hx,hu⟩ := SixLocal1.closed p hp h
    rw [nx] at hx
    exact (Option.some.inj hx).symm ▸ hu
  · obtain ⟨u,hx,hu⟩ := SixLocal2.closed p hp h
    rw [nx] at hx
    exact (Option.some.inj hx).symm ▸ hu
  · obtain ⟨u,hx,hu⟩ := SixLocal3.closed p hp h
    rw [nx] at hx
    exact (Option.some.inj hx).symm ▸ hu
  · obtain ⟨u,hx,hu⟩ := SixLocal4.closed p hp h
    rw [nx] at hx
    exact (Option.some.inj hx).symm ▸ hu
  · obtain ⟨u,hx,hu⟩ := SixLocal5.closed p hp h
    rw [nx] at hx
    exact (Option.some.inj hx).symm ▸ hu
  · obtain ⟨u,hx,hu⟩ := SixLocal6.closed p hp h
    rw [nx] at hx
    exact (Option.some.inj hx).symm ▸ hu

/-- Every member of every periodic orbit of the digit-count map belongs to the explicit catalogue. -/
theorem complete_catalogue (o : ℕ → State) (n : ℕ) (hn : 0<n) (cycle : Function.Periodic o n)
    (digits : ∀ i, Valid (o i)) (steps : ∀ i, next (o i)=some (o (i+1))) :
    ∀ i, Listed (o i) :=
  cycle_from_descent escape zero_bound listed_closed o n hn cycle digits steps

end SixDynamics
