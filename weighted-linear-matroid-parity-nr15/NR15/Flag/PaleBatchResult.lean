import NR15.Flag.PaleBatchRead

/-! Combined statement for the enlarged roster, immutable tags,
surviving-order quota and output probes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Batch
open NR53 NR15.Run Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck Bundle Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j n m a k : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d D : Ledger F N L}


def Shape (d D : Ledger F N L) (x : Input F) (src : ℕ → L) :=
  Fringe.Shape d D 0 (width x) (column N x) (marks d x src)
    (rates (bundle x)) (seat x) (exitPrice x)

variable {x : Input F} {tag : L → ℕ} {src : ℕ → L}
  (st : Resides d (handle x).1 tag (old x) (base x) k)
  (v : Shape d D x src)
  (leaf : ∀ i < pairs x, TagTree.Valid (old x) (base x) (tag (src i)) {tag (src i)} 2)
  (s : ∀ i < pairs x, (row x i).2.1.2.2 = tag (src i))

include st leaf s in
theorem tokens (t : j < width x) :
    TagTree.Valid (tree (bundle x)) (base x + width x) (base x+j)
      ((marks d x src j).image tag) (2 + (k+4)) := by
  have m : j/2 < pairs x := by unfold width at t; omega
  let B := tree (bundle x)
  have a : TagTree.Agrees (old x) B (base x) := keeps (bundle x)
  have l := Nat.le_add_right (base x) (width x)
  have c := (leaf _ m).grow a l le_rfl
  have q : serial (bundle x) j = tag (src (j/2)) := s _ m
  have g := appended (s:=bundle x) t
  rw [q] at g
  rw [marks,image_union,image_singleton]
  exact Counter.Fork.valid st c a l (Nat.add_lt_add_left t _) g

include st leaf s v in
theorem resides : Resides D (run x).1.1 tag (run x).1.2 (base x+width x) (k+4) :=
  Fringe.resides (y:=install (bundle x)) v st (keeps _) (fun _ h => tokens st leaf s h)
    (Nat.le_add_right _ _)

include st v in
theorem reads {M : Mem F} {φ : Module.Dual F (Fin N → F)} {u : Bool}
    (h : Shows d (handle x).1 φ u M)
    (z : u = false → ∀ j < width x, M (base x+j) = φ (column N x j)) :
    Shows D (run x).1.1 φ u M :=
  Fringe.shows (y:=install (bundle x)) v st.toStores h z

theorem flow {u : Bool} {b : Packet} {g : Script.Act F}
    (f : Bundle.Flow b (handle x).1 u n g) (m : n ≤ base x) :
    Bundle.Flow b (run x).1.1 u n g :=
  Fringe.flow (y:=install (bundle x)) f m

theorem charge {u : Bool} {g : Script.Act F}
    (f : Bundle.Charge (handle x).1 u n g k) :
    Bundle.Charge (run x).1.1 u n g (k+(if u then 0 else width x)) :=
  Fringe.charge (y:=install (bundle x)) f

end NR15.Flag.Ordered.Pale.Batch

