import Rank2.OnlineStrips.Budget

/-! Online assembly of the frame update followed by the verified
rectangular cache refresh. No source continuations are enumerated. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8192

namespace Rank2.OnlineStrips
open Forest Forest.Space Online UniformForest UniformForest.Queue OnlineFrame
variable {m p n a b c d w h : ℕ} {I J T : Type} {A B : Wire} {Y Z : Memory m p}
  {e : I → Line m} {q : T → Line m}

variable [Fintype I] {s : Curtain Y e}
open Frame Canvas

open scoped Classical
variable [Fintype J] [Address J] [Listing J]
    {v : Code A s.wire}
    {left : Bank A (Line m) J} {right : Bank A J (Line m)}
    {core : Bank A (Line m) (Line m)}

variable [Fintype T] [Address I] [Address T] [Listing T] [Listing I]
    [DecidableEq I] [DecidableEq T] [Numbered T] [Ranked T]
    {r : Renovate Y Z e q} {y : Bank A I (Line m)}
    {u : Bank A (I ⊕ T) (Line m)}

structure Issue (r : Renovate Y Z e q) (s : Curtain Y e) (v : Code A s.wire)
    (y : Bank A I (Line m)) (u : Bank A (I ⊕ T) (Line m))
    (left : Bank A (Line m) J) (right : Bank A J (Line m))
    (core : Bank A (Line m) (Line m)) (c b : ℕ) where
  repair : Correction s v left right core c b
  old : Layout Y
  now : Layout Z
  cols : Columns (Sum.elim e q)
  before : ∀ i j, EC (y i j) c b
  current : ∀ i j, EC (u i j) c b
  rows : Fintype.card (I ⊕ T) ≤ 2*m
  span : Address.span (I ⊕ T) ≤ 16*(m+1)
  base : Listing.fee I ≤ 32
  extra : Listing.fee T ≤ 4
  room : 5*b+2*levels m+2048 ≤ c

namespace Issue
variable (t : Issue r s v y u left right core c b)

@[macro_inline] def service : Delivery r (s.frames v) y u c (b+3) where
  old := t.old
  now := t.now
  cols := t.cols
  headers := t.repair.old.pull t.repair.cloth (by have := t.room;omega)
  before i j := (t.before i j).mono le_rfl (by omega)
  current i j := (t.current i j).mono le_rfl (by omega)
  rows := t.rows
  span := t.span
  fee := by have := t.extra;omega
  enough := by have := t.room;omega

end Issue
end Rank2.OnlineStrips
