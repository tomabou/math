import Rank2.OnlineInner.Boxes

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Blocks
variable {u : ℕ}

@[noinline,nospecialize] def leftEval (P : Guard (Code A (Board.Buffer d m L)))
    (i j : Guard (SiteAddr A m)) (e : EC P.spec permit 64)
    (f : EC i.spec permit 64) (g : EC j.spec permit 64)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage A K) :=
  (BoxRuns.leftEC e f g (by decide)).run h x

@[noinline,nospecialize] def leftAt (P : Guard (Code A (Board.Buffer d m L)))
    (i j : Guard (SiteAddr A m)) (e : EC P.spec permit 64)
    (f : EC i.spec permit 64) (g : EC j.spec permit 64) :
    EC (Board.left P.spec i.spec j.spec) permit 4 where
  run h x := leftEval P i j e f g h x
  ok := fun h _ _ hx => (BoxRuns.leftEC e f g (by decide)).ok h hx
  same := fun h l x => (BoxRuns.leftEC e f g (by decide)).same h l x

@[macro_inline] def left {P : Code A (Board.Buffer d m L)} {i j : SiteAddr A m}
    (e : EC P permit u) (f : EC i permit a) (g : EC j permit b)
    (hu : u ≤ 64) (ha : a ≤ 64) (hb : b ≤ 64) :
    EC (Board.left P i j) permit 4 :=
  (leftAt (Guard.wrap P) (Guard.wrap i) (Guard.wrap j)
    ((e.up hu).adjust (Guard.spec_wrap _).symm)
    ((f.up ha).adjust (Guard.spec_wrap _).symm)
    ((g.up hb).adjust (Guard.spec_wrap _).symm)).adjust (by simp only [Guard.spec_wrap])

@[noinline,nospecialize] def rightEval (P : Guard (Code A (Board.Buffer d m L)))
    (i j : Guard (SiteAddr A m)) (e : EC P.spec permit 64)
    (f : EC i.spec permit 64) (g : EC j.spec permit 64)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage A K) :=
  (BoxRuns.rightEC e f g (by decide)).run h x

@[noinline,nospecialize] def rightAt (P : Guard (Code A (Board.Buffer d m L)))
    (i j : Guard (SiteAddr A m)) (e : EC P.spec permit 64)
    (f : EC i.spec permit 64) (g : EC j.spec permit 64) :
    EC (Board.right P.spec i.spec j.spec) permit 4 where
  run h x := rightEval P i j e f g h x
  ok := fun h _ _ hx => (BoxRuns.rightEC e f g (by decide)).ok h hx
  same := fun h l x => (BoxRuns.rightEC e f g (by decide)).same h l x

@[macro_inline] def right {P : Code A (Board.Buffer d m L)} {i j : SiteAddr A m}
    (e : EC P permit u) (f : EC i permit a) (g : EC j permit b)
    (hu : u ≤ 64) (ha : a ≤ 64) (hb : b ≤ 64) :
    EC (Board.right P i j) permit 4 :=
  (rightAt (Guard.wrap P) (Guard.wrap i) (Guard.wrap j)
    ((e.up hu).adjust (Guard.spec_wrap _).symm)
    ((f.up ha).adjust (Guard.spec_wrap _).symm)
    ((g.up hb).adjust (Guard.spec_wrap _).symm)).adjust (by simp only [Guard.spec_wrap])

@[noinline,nospecialize] def readerEval (P : Guard (Code A (Board.Buffer d m L)))
    (i j : Guard (SiteAddr A m)) (e : EC P.spec permit 64)
    (f : EC i.spec permit 64) (g : EC j.spec permit 64)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage A K) :=
  (BoxRuns.readerEC e f g (by decide)).run h x

@[noinline,nospecialize] def readerAt (P : Guard (Code A (Board.Buffer d m L)))
    (i j : Guard (SiteAddr A m)) (e : EC P.spec permit 64)
    (f : EC i.spec permit 64) (g : EC j.spec permit 64) :
    EC (Board.reader P.spec i.spec j.spec) permit 32 where
  run h x := readerEval P i j e f g h x
  ok := fun h _ _ hx => (BoxRuns.readerEC e f g (by decide)).ok h hx
  same := fun h l x => (BoxRuns.readerEC e f g (by decide)).same h l x

@[macro_inline] def reader {P : Code A (Board.Buffer d m L)} {i j : SiteAddr A m}
    (e : EC P permit u) (f : EC i permit a) (g : EC j permit b)
    (hu : u ≤ 64) (ha : a ≤ 64) (hb : b ≤ 64) :
    EC (Board.reader P i j) permit 32 :=
  (readerAt (Guard.wrap P) (Guard.wrap i) (Guard.wrap j)
    ((e.up hu).adjust (Guard.spec_wrap _).symm)
    ((f.up ha).adjust (Guard.spec_wrap _).symm)
    ((g.up hb).adjust (Guard.spec_wrap _).symm)).adjust (by simp only [Guard.spec_wrap])

end Blocks

end Rank2.OnlineInner
