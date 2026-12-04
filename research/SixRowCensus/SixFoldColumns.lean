import SixFoldTable

/-! The arithmetic meaning of every mask and every edge of the finite transfer graph. -/
namespace SixFoldColumns
open SixFoldStats SixFoldLayers SixFoldTable

def palette : List ℕ := [7,14,28,56,15,30,60,31,62,63]
def rows : List ℕ := [0,1,2,3,4,5]
def age (s i : ℕ) := s / 4^i % 4
def white (s i : ℕ) : Bool := age s i != 0
def advanceAge (s m i : ℕ) := if m.testBit i then min 3 (age s i+1) else 0
def successor (s m : ℕ) := (rows.map (fun i => advanceAge s m i * 4^i)).sum
def overlaps (s m : ℕ) := rows.any (fun i => white s i && m.testBit i)
def closed (s m : ℕ) := rows.all (fun i => age s i==0 || age s i==3 || m.testBit i)
def ink (m : ℕ) := rows.countP (fun i => !m.testBit i)
def changes (s m : ℕ) := rows.countP (fun i => white s i != m.testBit i)
def possible (s m : ℕ) : Bool :=
  if m=0 then s==0 else palette.contains m && (s==0 || overlaps s m) && closed s m
def clueGain (s m : ℕ) := if m=0 then 0 else 2+changes s m

def centered (s : ℕ) (odd : Bool) (m : ℕ) : Bool :=
  if odd then
    if m=0 then s==0 else
      (m==30 || m==63) && (s==0 || overlaps s m) && rows.all fun i =>
        if m.testBit i then decide (3 ≤ age s i+1+age s (5-i))
        else (age s i==0 || age s i==3) && (age s (5-i)==0 || age s (5-i)==3)
  else m==0 && (s==0 || ((rows.any (fun i => white s i && white s (5-i))) &&
    rows.all (fun i => age s i+age s (5-i)==0 || decide (3 ≤ age s i+age s (5-i)))))

def closeClues (s : ℕ) (odd : Bool) (m : ℕ) :=
  if odd then (if m=0 then 0 else 1+changes s m)
  else (rows.countP (fun i => white s i != white s (5-i)))/2

def closeInk (odd : Bool) (m : ℕ) := if odd then ink m/2 else 0

def accord (i : Fin 234) : Bool := Id.run do
  let s := codes[(i:ℕ)]?.getD 4096
  let es := arcs[(i:ℕ)]?.getD []
  let masks := (0::palette).filter (possible s)
  if es.map Prod.fst != masks then return false
  if !(es.all fun (m,d,g,b) =>
    d<234 && codes[d]?==some (successor s m) && g==clueGain s m && b==ink m) then return false
  return [false,true].all fun odd =>
    let cs := ((centers odd)[(i:ℕ)]?).getD []
    let ms := (if odd then [0,30,63] else [0]).filter (centered s odd)
    cs==ms.map (fun m => (m,closeClues s odd m,closeInk odd m))

set_option maxRecDepth 60000 in
theorem dimensions : codes.size=234 ∧ arcs.size=234 ∧ evenEnds.size=234 ∧ oddEnds.size=234 ∧ codes[0]?=some 0 := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem all_transitions : ∀ i : Fin 234, accord i=true := by decide +kernel

end SixFoldColumns
