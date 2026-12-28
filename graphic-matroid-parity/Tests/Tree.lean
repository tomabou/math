import GMP.Tree

namespace GMP.Tree.Examples

def sample : Outer.Board := ((5,#[2,1,1,4,0,1,4,2]),#[true,false])

def rows := (setup sample).1.2

-- The nontrivial tree is rooted at vertex 4, followed by 1 and 2.
#guard (setup sample).1.1 == sample
#guard rows.size == capacity 5 2
#guard row rows 0 == blank
#guard row rows 1 == (true,2,3)
#guard row rows 2 == (true,1,3)
#guard row rows 3 == (false,4,1)
#guard row rows 4 == (false,0,2)
#guard row rows 5 == (true,4,5)
#guard row rows 6 == blank
#guard row rows 7 == blank
#guard row rows 8 == (true,3,4)
#guard row rows 9 == (true,0,3)
#guard row rows 10 == blank
#guard (setup sample).2 ≤ 52 + 57*5 + 224*2
#guard (setup ((0,#[]),#[])).1.2 == #[blank,blank,blank]
#guard (setup ((1,#[0,0,0,0]),#[false])).1.2[3]? == some (true,0,1)

end GMP.Tree.Examples
