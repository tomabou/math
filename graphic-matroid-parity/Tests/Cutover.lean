import GMP.Compact.Program

/-!
# Two cutoffs on a single reduced input

The 12 original labels of the repeated example have 4 distinct
surviving types. With cutoff 3 the observer stops at the call to
the general continuation. We supply a continuation which tests all
subsets of the 4 surviving labels. The ordered event trace includes
the unsuccessful cutoff check, the resumed enumeration and recovery.
-/

namespace GMP.Compact.Cutover

private def data : Array ℕ := #[0,4,1,4, 0,1,0,2, 1,3,3,4, 1,2,2,4]
private def raw : GMP.Input := (16,data ++ data ++ data)

private def fallback : GraphicCode :=
  Shortcut.compile [Enumerate.front 4] (.input .fst (.alloc .bit .arg (.lit .bit false)))

private def check : Bool :=
  let s := probe 3 raw
  match s.1 with
  | .inl _ => false
  | .inr (ids,g) =>
    let a := fallback.eval g
    let tail := back ids a.1
    let b := (algorithm 3 fallback).eval raw
    let early := probe 4 raw
    ids == #[0,1,2,3,0,0,0,0,0,0,0,0] && g == (5,data) &&
      a.1 == #[false,true,true,false] && tail.1 == b.1 &&
      b.1 == #[false,true,true,false,false,false,false,false,false,false,false,false] &&
      b.2 == s.2 ++ (a.2 ++ .assign :: tail.2) &&
      s.2.length == 9734 && a.2.length == 5511 && tail.2.length == 241 &&
      b.2.length == 15487 && early.2.length == 15466 &&
      match early.1 with
      | .inl bits => bits == b.1
      | .inr _ => false

#guard check

end GMP.Compact.Cutover
