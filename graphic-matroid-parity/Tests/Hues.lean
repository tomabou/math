import GMP.Hues.Private

/-! Repeated probes with tied colors, a physical reversal and an erased reference. -/
namespace GMP.Hues.Examples

def data : Array Shell.Meta := #[(1,2,0,0,3,0,0,false),(1,2,0,0,3,0,0,false),
  (1,2,0,0,3,0,0,false),(1,2,0,0,3,0,0,false),(1,2,0,0,3,2,0,false),
  Shell.Meta.blank,(3,2,0,0,8,1,6,true),Shell.Meta.blank,(3,2,0,0,8,1,6,true)]

def stored := start data
def table := Private.prepare data
def ready : Private.Desk := (table.1.2,stored.1.2)

#guard stored.1.1 == data && table.1.1 == data
#guard stored.2 > 0 && table.2 > 0
#guard (access.alive (ready.2,5)).1 == false
#guard (access.palette.row.read (ready.2,9)).1 == 7

def permitted (z : Private.Desk) (p : Private.Request) (i : ℕ) : Bool :=
  let w := Private.headAt (data,i)
  let c := (access.palette.row.read (z.2,i+1)).1
  let f := p.2.2.1
  let ban := p.2.2.2
  (access.alive (z.2,i)).1 && w.1 == p.1 && w.2.1 == p.2.1 &&
    (!ban.1 || c != ban.2+1) && ((w.2.2 == f.2.1) != (w.2.2 == f.2.2))

def suite (x : Private.Desk) : Private.Desk × Bool := Id.run do
  let mut z := x
  for b in [false,true] do
    for j in [0,4,9,10] do
      for k in [0,4,9,10] do
        for ban in ([(false,0),(true,0),(true,1),(true,2),(true,3),
            (true,4),(true,6),(true,8),(true,99)] : List Queries.Classes.Ban) do
          let p := (2,b,(true,j,k),ban)
          let v := Private.probe (z,p)
          let good := (List.range data.size).filter (permitted z p)
          if !(if v.1.2 == 0 then good.isEmpty else good.contains (v.1.2-1)) then
            return (z,false)
          z := v.1.1
  return (z,true)

def startTest := suite ready
def left := (merge (startTest.1.2,2,0,1)).1
def right := (merge (left,2,1,2)).1
def lost := (erase (right,2,0)).1
def next := suite (startTest.1.1,lost)
def endTable := (merge (next.1.2,2,2,3)).1
def done := suite (next.1.1,endTable)

#guard startTest.2 && next.2 && done.2
#guard (access.alive (lost,0)).1 == false
#guard (access.palette.row.read (lost,1)).1 == 3
#guard (access.palette.ref.read (endTable,1)).1 == 4
#guard (reference (endTable,false,3)).1 == 0
#guard (reference (endTable,true,2)).1 == 0
#guard (reference (endTable,true,99)).1 == 0
#guard (access.palette.ref.read (endTable,(reference (endTable,true,3)).1)).1 == 4
#guard (Private.probe (done.1,2,false,(true,4,0),true,3)).1.2 == 0
#guard (Private.probe (done.1,2,true,(true,0,4),true,3)).1.2 == 5
#guard (Private.probe (done.1,2,false,(true,9,9),false,0)).1.2 == 0

end GMP.Hues.Examples

#print axioms GMP.Hues.start_checked
#print axioms GMP.Hues.start_spec
#print axioms GMP.Hues.start_le
#print axioms GMP.Hues.Valid.merge
#print axioms GMP.Hues.Valid.erase
#print axioms GMP.Hues.Valid.reference
#print axioms GMP.Hues.reference_expr
#print axioms GMP.Hues.names
#print axioms GMP.Hues.changes
#print axioms GMP.Hues.Private.prepare_checked
#print axioms GMP.Hues.Private.prepare_spec
#print axioms GMP.Hues.Private.probe_checked
#print axioms GMP.Hues.Private.probe_spec
#print axioms GMP.Hues.Private.probe_constant
#print axioms GMP.Hues.Private.later
