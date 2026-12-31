import Rank2.UniformForest.Examiner

/-! Component rows following the join pass. This order is by physical
vertex, not by queue time. The representative of an old tree may differ
from its stored root, so we keep both numbers. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Screening

variable {B E : Support m} {A : Wire} {c : ℕ}
    {I : Type} [Fintype I] {f : I → Fin p} {r : Bank A (Line m) I}
    {a : Bank A (Line m) Unit} {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {x : Activation.Spots m p} {s : Pointers E p} {d : Road m}
    {G : Tree B} {z : Fin m}

variable {Y : Memory m p} {J : Journal Y} {P : Draft J} {H : Draft.Shape J}
    {D : Sheet m} {l : Bits m} {F : Scan.Frames m} {i : P.Nodes}


@[macro_inline] def index (P : Draft J) : P.Nodes ↪ Fin m := ⟨Subtype.val,Subtype.val_injective⟩

structure Directory (m : ℕ) where
  rows : Slots.Book m m
  valid : rows.Valid

namespace Directory

def owner (l : Bits m) (F : Scan.Frames m) (v : Fin m) :=
  if l.get v then some (F.ticket.get v).root else none

def build (l : Bits m) (F : Scan.Frames m) : Run (Directory m) :=
  let s := fill (fun v => Run.step (owner l F v) 16)
  let d := Slots.build s.val
  ⟨⟨d.val,(Slots.build_ok _).val.2⟩,s.work+d.work+16,max s.peak d.peak⟩

def Table (P : Draft J) (y : Directory m) : Prop :=
  ∀ v, y.rows.owners.get v =
    if P.D v then some (P.snapshot.names v).root else none

theorem built (hl : ∀ v, l.get v = P.D v) (hf : Decoded P F) :
    Post (build l F) (150*m+160) 0 (Table P) := by
  let t := fun v => Run.step (owner l F v) 16
  have hv := fill_ok (f:=t) (w:=16) (b:=0) (P:=fun v a => a=owner l F v)
    (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  have hd := Slots.build_ok (fill t).val
  refine ⟨?_,?_,max_le hv.peak hd.peak⟩
  · intro v
    change (Slots.build (fill t).val).val.owners.get v = _
    rw [hd.val.1,hv.val,owner,hl,hf.1]
  · have h₁ := hd.work
    have h₂ := hv.work
    change (fill t).work + (Slots.build (fill t).val).work + 16 ≤ _
    simp only [fillW,Slots.buildW] at h₁ h₂
    omega

variable {y : Directory m}

def road (y : Directory m) (v : Fin m) : Road m := ⟨_,y.rows,v,y.valid⟩
def here (y : Directory m) (v : Fin m) : Bool := y.rows.owners.get v == some v

theorem fits (hy : Table P y) (i : P.Nodes) :
    (y.road i.val).Fits (P.shape i) := by
  intro v
  change y.rows.owners.get v = some i.val ↔ _
  rw [hy]
  constructor
  · intro h
    split at h
    · exact (P.snapshot.exact.area i v).mpr (Option.some.inj h)
    · contradiction
  · intro h
    rw [ite_eq_left (show P.D v = true from P.legal.graph.partition.inside i v h),(P.snapshot.exact.area i v).mp h]

theorem here_iff (hy : Table P y) (v : Fin m) :
    y.here v = true ↔ v ∈ Set.range (index P) := by
  rw [here,beq_iff_eq]
  constructor
  · intro h
    rw [hy] at h
    split at h
    · rename_i hv
      obtain ⟨i,hi⟩ := P.legal.graph.partition.cover v hv
      exact ⟨i,((P.snapshot.exact.area i v).mp hi).symm.trans (Option.some.inj h)⟩
    · contradiction
  · rintro ⟨i,rfl⟩
    exact (fits hy i _).mpr ((Graph.mem ..).mpr (.refl ..))

end Directory
end Screening
end Rank2.UniformForest
