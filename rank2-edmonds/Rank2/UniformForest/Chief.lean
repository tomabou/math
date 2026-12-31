import Rank2.UniformForest.Census

/-! Read the inherited root and the two suppression bits physically. -/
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


def inherited (D : Sheet m) (F : Scan.Frames m) (v : Fin m) : Fin m :=
  if (F.advice.get v).keep then (D.read v).owner.getD v else v

def enabled (F : Scan.Frames m) (v : Fin m) : Bool :=
  !(F.advice.get v).locked.1 && !(F.advice.get v).outer.1

theorem enabled_eq (hf : Decoded P F) (i : P.Nodes) :
    enabled F i.val = P.openForTests i := by simp only [enabled,hf.2,Draft.openForTests]

theorem inherited_eq (hd : Describes D Y) (hf : Decoded P F) (i : P.Nodes) :
    inherited D F i.val = (P.tree i).root := by
  rw [inherited,hf.2,Draft.tree,Bfs.Snapshot.tree]
  split
  · rename_i hi
    rw [(Events.transported _ _).1]
    exact congrArg (fun u : Option (Fin m) => u.getD i.val) (hd.name _ _
      (P.legal.old.owner_mem _ (P.snapshot.existing i hi)))
  · rfl

end Screening
end Rank2.UniformForest
