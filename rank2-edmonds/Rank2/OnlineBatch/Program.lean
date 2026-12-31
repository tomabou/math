import Rank2.OnlineBatch.Obtain
import Rank2.OnlineBatch.Look
import Rank2.OnlineBatch.Current
import Rank2.OnlineBatch.Replicate
import Rank2.Large.Execute

/-! Physical representations for one trial. The masks and group
dictionaries change with the input. The kernel sizes and the two-key
arithmetic depend only on the dimensions. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing

structure Badge (m : ℕ) (C : Type) [Fintype C] where
  support : Finset (Fin m)
  signs : Signs (Fin m) (Line m) C
  pieces : Reader C (Finset (Line m))

def Badge.logical {m : ℕ} {C : Type} [Fintype C] (t : Badge m C) :
    Trial.Label m C := ⟨t.support,t.signs.logical,t.pieces.view⟩

structure Frame (m : ℕ) (I J C U : Type) [Fintype C] where
  W : Finset (Fin m)
  lines : Finset (Line m)
  lines_eq : lines = coords W
  Y : Finset I
  Z : Finset J
  groups : Districts (Fin m)
  pivots : Slots (C × Bool) (Finset U)
  panel : Finset U

structure Files (m q : ℕ) (J B : Type) [Fintype B] where
  marks : Slots B (Finset J)
  masks : Book B m q

variable {m d s q n k : ℕ} {I J C U B : Type} [Fintype C] [Fintype I] [Fintype J] [Fintype B]

def Frame.logical (t : Frame m I J C U) : Trial.View m I J C U :=
  ⟨t.W,t.Y,t.Z,t.groups.logical,Slots.view id t.pivots,t.panel⟩

def Frame.site (t : Frame m I J C U) : Site m I J :=
  ⟨t.lines,t.Y,t.Z⟩

omit [Fintype I] [Fintype J] in
theorem Frame.site_eq (t : Frame m I J C U) : t.site = t.logical.site := by
  unfold site logical Trial.View.site
  rw [t.lines_eq]

def Files.logical (t : Files m q J B) : Trial.Slots m q J B :=
  ⟨Slots.view id t.marks,pages t.masks⟩

variable [Fintype U] [Address I] [Address J] [Address C] [Address U] [Address B]
    [Listing I] [Listing J] [Listing C] [Listing U] [Listing B]

structure ProgramEC (p : Trial.Program d m s q n I J C U B) (k : ℕ) where
  levels : LevelEC p.kernels k
  steps : ℕ
  steps_eq : steps=p.steps
  keys : Keys (Fin m) U p.l
  keys_eq : keys=p.keys
  chunks : I ↪ Fin n × U
  chunks_eq : chunks=p.chunks
  blocks : BlocksEC p.batches
  full : SchemeEC p.full
  block : SchemeEC p.block
  align : AlignEC p.aligner
  left : EC p.leftMM k 0
  right : EC p.rightMM k 0
  rows : Fintype.card I ≤ 4*width m
  positive : 0 < Fintype.card U
  nonempty : 0 < Fintype.card B
  repetitions : ℕ
  repetitions_eq : repetitions=p.l

def overhead (m : ℕ) (I J C U B : Type) [Fintype B] [Fintype C]
    [Address I] [Address J] [Address C] [Address U] [Address B]
    [Listing I] [Listing J] [Listing C] [Listing U] [Listing B] :=
  16*limit m + 16*limit (Fintype.card B) + 16*limit (Fintype.card C) +
  16*limit (Fintype.card (C × Bool)) + 64*(fee I+fee J+fee C+fee U+fee B)+16384

end Rank2.Online.Batch
