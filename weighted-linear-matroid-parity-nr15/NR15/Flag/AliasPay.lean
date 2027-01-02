import NR15.Flag.AliasCopy
/-! Paying for mixed-color copies in both directions and for ancestor rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix.Relabel
open NR53 NR15.Run NR15.Flag.Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o t r h : ℕ} {δ : ℝ}
    {ι X : Type} {T : ι → ℝ}

variable {P R : Reg F N} {a b : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}
    {f : Mem ℕ} {I : Ids}

abbrev Table (F X : Type) := (Shelf × Shelf) × X × Grid F

def read (t : Bool) (mark : X → Mem ℕ) (x : Table F X) : Grid F :=
  if t then fun i j => x.2.2 (mark x.2.1 i) j
  else fun i j => x.2.2 i (mark x.2.1 j)

def tick (t c : Bool) (mark : X → Mem ℕ) (x : Table F X) :=
  applyAt x.1.1 x.1.2 c (read t mark x) x.2.2

variable {mark : X → Mem ℕ} (g : Fixed F (fun x : X × ℕ => mark x.1 x.2))
  (p : Budget T) (z : ι → Table F X)
  (room : ∀ i c, (area (z i).1.1 (z i).1.2 c : ℝ) ≤ T i)

include g p room in
theorem paid_tick (t c : Bool) (v : ι → Grid F) :
    Paid F (fun i => (z i,v i))
      (fun i => applyAt (z i).1.1 (z i).1.2 c (read t mark (z i)) (v i)) T := by
  have l : Fixed F (fun x : Table F X × Grid F => get x.1.1.1 (!c)) := by cases c <;> circuit
  have r : Fixed F (fun x : Table F X × Grid F => get x.1.1.2 c) := by cases c <;> circuit
  have u : Fixed F (fun x : ((Table F X × Grid F) × ℕ) × ℕ =>
      read t mark x.1.1.1 x.1.2 x.2) := by
    let b := Fixed.var (F:=F) (X:=((Table F X × Grid F) × ℕ) × ℕ)
    cases t
    · exact (b.fst.fst.fst.snd.snd.get b.fst.snd).get
        ((b.fst.fst.fst.snd.fst.pair b.snd).seq g)
    exact (b.fst.fst.fst.snd.snd.get ((b.fst.fst.fst.snd.fst.pair b.fst.snd).seq g)).get b.snd
  exact Tile.paid l r u Fixed.var.snd p (fun i => room i c)

include g p room in
theorem paid_pair (t : Bool) :
    Paid F z (fun i => paint (z i).1.1 (z i).1.2
      (read t mark (z i)) (read t mark (z i)) (z i).2.2) T := by
  have b := (Fixed.var (F:=F) (X:=Table F X)).paid z p
  have y := (b.pair b.snd.snd).seq (paid_tick g p z room t false _)
  exact (b.pair y).seq (paid_tick g p z room t true _)

variable {I₀ : ι → Ids} {A₀ A₁ D : ι → Shelf} {Y : ι → X} {V : ι → Grid F}

include g p in
theorem paid_copy (a₁ : bill T A₀ D) (b₁ : bill T D A₁) :
    Paid F (fun i => ((A₀ i,A₁ i),(D i,Y i,V i)))
      (fun i => second (A₁ i) (D i) (mark (Y i)) (first (A₀ i) (D i) (mark (Y i)) (V i))) T := by
  let x := fun i => ((A₀ i,A₁ i),(D i,Y i,V i))
  have w := (Fixed.var (F:=F) (X:=(Shelf × Shelf) × Shelf × X × Grid F)).paid x p
  have u := ((w.fst.fst.pair w.snd.fst).pair w.snd.snd).seq
    (paid_pair g p _ (fun i c => a₁ i c) false)
  exact ((w.snd.fst.pair w.fst.snd).pair (w.snd.snd.fst.pair u)).seq
    (paid_pair g p _ (fun i c => b₁ i c) true)

include g p in
theorem paid_tests (l : ∀ i, (Tile.cells (I₀ i) (get (D i) false) : ℝ) ≤ T i) :
    Paid F (fun i => ((I₀ i,D i),Y i,V i))
      (fun i => tests (I₀ i) (D i) (mark (Y i)) (V i)) T := by
  let U := (Ids × Shelf) × X × Grid F
  let x := Fixed.var (F:=F) (X:=(U × ℕ) × ℕ)
  exact Tile.paid (r:=fun u : U => u.1.1) (c:=fun u : U => get u.1.2 false)
    Fixed.var.fst.fst (by unfold U;circuit)
    ((x.fst.fst.snd.snd.get x.fst.snd).get ((x.fst.fst.snd.fst.pair x.snd).seq g))
    Fixed.var.snd.snd p l

end NR15.Flag.Aux.Mix.Relabel
