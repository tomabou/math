import GMP.Outer

namespace GMP.Outer.Examples

#guard (count 0).1 == 0
#guard (count 9).1 == 1
#guard (count 100).1 == 4
#guard (bits 100).1 == 8
#guard (configure 6561 3).1 == (3,6562,0,false)
#guard (configure 65536 5).1 == (5,104,1,false)
#guard (configure 4096 63).1 == (63,5,2,false)
#guard (configure 4096 64).1 == (64,1,3,false)

/-- A test fixture for the underfilled and terminal control paths.
It makes no claim of correctness on general boards. -/
def idle : Backend where
  table := ⟨fun z => Cost.ret (z.2,false),.value (.comp .snd (.save .bit (.lit .bit false)))⟩
  probe := ⟨fun z => Cost.ret (z.2,false),.value (.comp .snd (.save .bit (.lit .bit false)))⟩
  next := ⟨fun z => Cost.ret (z,true),.value (.save .bit (.lit .bit true))⟩

#guard ((solver idle).run (0,#[])).1 == #[]
#guard ((solver idle).run (9,#[6,3,3,2, 0,0,3,7, 8,2,6,8, 2,3,3,6, 5,7,7,5])).1 ==
  #[true,false,false,false,false]
#guard ((reduced idle).run (25,#[0,1,2,3])).1 == #[true]
#guard ((reduced idle).run (25,#[0,1,2,3])).2 > ((reduced idle).run (9,#[0,1,2,3])).2

end GMP.Outer.Examples
