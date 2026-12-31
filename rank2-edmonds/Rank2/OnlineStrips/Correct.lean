import Rank2.OnlineStrips.Ready

/-! Reading retained cells and adding their short corrections.
The only label entering a lookup is supplied by a verified row
directory. -/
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

structure Correction (s : Curtain Y e) (v : Code A s.wire)
    (left : Bank A (Line m) J) (right : Bank A J (Line m))
    (core : Bank A (Line m) (Line m)) (c b : ℕ) where
  old : Ready s
  cloth : EC v c b
  left : ∀ i j, EC (left i j) c b
  right : ∀ i j, EC (right i j) c b
  core : ∀ i j, EC (core i j) c b
  room : 2*b+128 ≤ c
  fee : Listing.fee J ≤ 16

namespace Correction
variable (t : Correction s v left right core c b)

@[macro_inline] def read (i j : Line m) (hh : Hit s.panels (i,j)) :
    EC (s.view v (some hh.choose) i j) c (b+19) := by
  let w := t.old.rows i
  let k := w.owner j hh
  have he : k.idx = hh.choose := w.unique j hh
  rw [← he]
  exact (t.cloth.seq EC.snd).seq ((t.old.cover.cell k i j).mono
    (by have := t.room;omega) le_rfl)

@[macro_inline] def one (i : Site m) :
    EC (reuse (s.frames v) (s.view v) left right core i) c b := by
  have hc := t.room
  let w := t.old.rows i.1
  unfold reuse
  if he : w.flag i.2 then
    have ho := (w.test _).mp he
    have hv : Hit (s.frames v) i := ho
    rw [dite_eq_left hv]
    have hL := t.fee
    exact ((t.read i.1 i.2 ho).add (OnlineFrame.fixed t.left t.right
      (by omega) (by omega) i.1 i.2) (by omega)).mono le_rfl (Nat.zero_le _)
  else
    have hv : ¬ Hit (s.frames v) i := mt (w.test _).mpr he
    rw [dite_eq_right hv]
    exact t.core _ _

variable [Fintype T] {u : Stands B Z (Sum.elim e q)}

@[macro_inline] def many (l : Range (Subtype (Hit u))) :
    EC (revise (s.frames v) u (s.view v) left right core) c 2 := by
  letI := l.listing
  have hc := t.room
  exact EC.tab (fun z => t.one z.val) (by change b+1+1 ≤ c;omega)
end Correction
end Rank2.OnlineStrips
