import Rank2.UniformForest.Needs

/-! Read one additional witness column from the shared strip. -/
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

variable {y : Directory m} {U : Support m} {t : Bundle P}
open scoped Classical


open Exterior (Work)
namespace Ask

noncomputable def cell (A : Wire) (m : ℕ) (i j : Line n) (a t : Fin p) :
    Code (Work A m n p) Flag :=
  let q : Bank (Work A m n p) (Line n) (Palette.East m (Channel p)) :=
    Code.get (.seq .snd .snd)
  let read := fun i c => q i (.inr (.inl c))
  Forest.Branch.nz (.sub (.mul (read i t) (read j a)) (.mul (read i a) (read j t)))

noncomputable def job (A : Wire) (m : ℕ) (i j : Line n) (a : Fin p) :=
  Flow.first (cell A m i j a) (Online.ordered Finset.univ)

def item (A : Wire) (m : ℕ) (i j : Line n) (a t : Fin p) :
    EC (cell A m i j a t) 256 1 := by
  unfold cell
  dsimp only
  exact prepare (Reader.nonzero (by emit_ec) (by decide))

def search (A : Wire) (m : ℕ) (i j : Line n) (a : Fin p) :
    Marks (job A m i j a) id 256 1 :=
  Search.ordered (item A m i j a) (by decide)

@[macro_inline] def row (hd : d.Fits U) (i : Line m) (hi : U i.1 = true) : Line d.size :=
  ((d.seek i.1).get (by rw [hd.seek hi]; rfl),i.2)

theorem row_eq (hd : d.Fits U) (i : Line m) (hi : U i.1 = true) :
    row hd i hi = (Fin.cast hd.card.symm (Challenge.lift U i hi).1,i.2) := by
  simp [row,hd.seek hi,Challenge.lift]

theorem change (A : Wire) (m : ℕ) (h : n=k) (i j : Line k) (a : Fin p) :
    Marks (job A m (Fin.cast h.symm i.1,i.2) (Fin.cast h.symm j.1,j.2) a) id 256 1 =
      Marks (job A m i j a) id 256 1 := by
  subst k
  rfl

@[macro_inline] def query (A : Wire) (hd : d.Fits U) (i j : Line m)
    (hi : U i.1 = true) (hj : U j.1 = true) (a : Fin p) :
    Marks (job A m (Challenge.lift U i hi) (Challenge.lift U j hj) a) id 256 1 :=
  Eq.mp (show Marks (job A m (row hd i hi) (row hd j hj) a) id 256 1 = _ by
    rw [row_eq,row_eq]
    exact change A m hd.card (Challenge.lift U i hi) (Challenge.lift U j hj) a)
    (search A m (row hd i hi) (row hd j hj) a)

end Ask
end Screening
end Rank2.UniformForest
