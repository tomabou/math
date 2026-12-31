import Rank2.UniformForest.FreshPanel
import Rank2.OnlineBristle.Poll
import Rank2.Forest.Inspection

/-! Banks delivered to one inspection, with the arithmetic chart and
both views of the normalized cached basis. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Online Circuit Epoch
namespace Inspect

variable {n m p d c t b w k z u a h : ℕ}
    {K : Type} [Field K] [DecidableEq K] {A : Wire}
    {f : Rates} {j : Design m n p} {s : Lane m p}
    {r : Registers A s d n} {q : Meso.Delay.Handler m n p s.delay}
    {y : Sight A s.Y}


structure Background (s : Lane m p) where
  book : Queue.Ledger s.book
  columns : Queue.Columns s.e
  finite : Fintype s.I
  depth : ℕ
  held : depth = s.delay

structure Live (r : Registers A s d n) (c a : ℕ) where
  held : EC r.held c a
  left : ∀ i j, EC (r.first i j) c a
  main : ∀ i j, EC (Code.get r.main i j) c a
  live : ∀ i, EC (Code.get r.live i ()) c a

structure Projected (r : Registers A s d n) (y : Sight A s.Y) (c w : ℕ) where
  left : ∀ i j, EC (Cup.projected s.Y s.e (.seq r.cache .fst) y.rows i j) c w
  middle : ∀ i j, EC (Cup.projected s.Y s.e (.seq r.cache .snd) y.rows i j) c w

abbrev Panels (r : Registers A s d n) (y : Sight A s.Y) (k c w : ℕ) :=
  Queue.Panels s.Y (Ballot.targets s.Y k)
    (Canvas.shelves s.cover.panels (s.cover.view r.cloth) y.rows) c w

@[macro_inline] def primary (v : Background s) (l : Live r c a)
    (t : Queue.Chart y c b) (P : Projected r y c w)
    (hc : 2*b+a+w+528 ≤ c) :
    FF (Inspection.primary r y) c 24 := by
  unfold Inspection.primary
  exact Queue.primaryWith (fi:=s.finI) (I:=s.I) (e:=s.e) (A:=A) (m:=m) (p:=p) (n:=n) (c:=c) (k:=a) (b:=b) (w:=w) (s:=y) (x:=Cup.projected s.Y s.e (.seq r.cache .fst) y.rows) (l₀:=r.first) (fun _ => v.finite) t v.columns l.left P.left hc

@[macro_inline] def single (v : Background s) (l : Live r c a)
    (t : Queue.Chart y c b) (P : Projected r y c w)
    (d : Queue.Flags s.Y (Ballot.targets s.Y k))
    (p₀ : Panels r y k c w)
    (hc : 2*b+a+w+528 ≤ c) :
    FF' (Reserve.pollOn s.tracks s.book y s.e (Code.get r.live)
      (Cup.projected s.Y s.e (.seq r.cache .snd) y.rows)
      (Canvas.shelves s.cover.panels (s.cover.view r.cloth) y.rows) (Ballot.targets s.Y k))
      (Queue.Vote.view s.Y) c (512*(m+1)) := by
  exact Queue.pollWith (fi:=s.finI) (I:=s.I) (e:=s.e) (A:=A) (m:=m) (p:=p) (c:=c) (k:=a) (b:=b) (w:=w) (U:=Ballot.targets s.Y k)
    (R:=Canvas.shelves s.cover.panels (s.cover.view r.cloth) y.rows) (book:=s.book) (s:=y) (a₁:=Code.get r.live)
    (z₁:=Cup.projected s.Y s.e (.seq r.cache .snd) y.rows) (fun _ => v.finite) s.tracks v.book t v.columns d p₀ P.middle l.live hc

end Inspect
end Rank2.UniformForest

