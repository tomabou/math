import GMP.Tree
import GMP.Tour

namespace GMP.Tour.Examples

private def sample : Outer.Board := ((5,#[2,1,1,4,0,1,4,2]),#[true,false])
private def rows := (Tree.setup sample).1.2

-- The chosen leaf edge 2→1 is replaced by 4→2. A second edit
-- attaches 0 to 1 and removes the completion edge at 0.
private def rows1 := (rows.setIfInBounds 1 Tree.blank).setIfInBounds 4 (true,0,0)
private def rows2 := (rows1.setIfInBounds 5 Tree.blank).setIfInBounds 3 (true,0,0)
private def v0 := (History.init sample.1 rows 6).1
private def v1 := (History.append v0 #[1,4]).1
private def v2 := (History.append v1 #[5,3]).1
private def v3 := (History.append v2 #[3,5]).1
private def v4 := (History.append v3 #[4,1]).1

private def orderAt (d : History.Data) (i : ℕ) :=
  (List.range 24).map fun x => (History.lookup d i x).1

private def rebuilt (a : Array Tree.Row) :=
  let p := (setup sample.1 a).1
  (List.range 24).map (rankAt p)

#guard (History.init (0,#[]) #[Tree.blank,Tree.blank,Tree.blank] 0).1.1.1 == #[(0,0)]
#guard v0.1.2 == (6,24,6,0)
#guard v4.1.2 == (6,24,6,4)
#guard v4.2.size == 28
#guard (History.access v0 1 4).1 == 1
#guard (History.access v1 4 1).1 == 1
#guard (History.access v0 1 3).1 == 0
#guard orderAt v4 0 == rebuilt rows
#guard orderAt v4 1 == rebuilt rows1
#guard orderAt v4 2 == rebuilt rows2
#guard orderAt v4 3 == rebuilt rows1
#guard orderAt v4 4 == rebuilt rows
#guard (orderAt v4 1).map (fun i => (History.between v4.2 6 1 2 i).1) == orderAt v4 2
#guard (orderAt v4 2).map (fun i => (History.between v4.2 6 2 1 i).1) == orderAt v4 1
#guard (History.append v3 #[4,1]).2 + History.credit 6 5 4 6 ≤
    History.appendCost 6 5 2 + History.credit 6 5 3 6

end GMP.Tour.Examples
