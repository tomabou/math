import GMP.Tour.Compose
import GMP.Tour.Exchange

open GMP.Tour

private def applyAll (t : Table) (n bits : ℕ) :=
  (List.range n).map (fun i => (travel t bits i).1)

private def steady := (exchange #[] 5 3).1
private def cross := (exchange #[(0,2),(1,3)] 5 3).1
private def other := (exchange #[(1,5),(3,6)] 10 4).1
private def cancel := (compose other other.swap 10 4).1

#guard steady.1 == #[(0,0,5)]
#guard steady.2 == steady.1
#guard applyAll cross.1 5 3 == [0,3,2,1,4]
#guard applyAll cross.2 5 3 == [0,3,2,1,4]
#guard applyAll other.1 10 4 == [0,1,5,6,3,4,2,7,8,9]
#guard applyAll other.2 10 4 == [0,1,6,4,5,2,3,7,8,9]
#guard cancel.1.size == 10
#guard applyAll cancel.1 10 4 == List.range 10
#guard applyAll cancel.2 10 4 == List.range 10
