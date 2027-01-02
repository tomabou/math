import NR53.WideLabInvocationPaid
import NR53.WideLabRequestLocal
import NR53.FlipFixed
import NR53.WideLabLedgerIndexCost

/-! Materialize precisely the requested rows of a possibly reflected and reindexed matrix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}
variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}
open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}
  {u₀ u₁ : Assay F} {c₀ c₁ : Call F}

section

abbrev Raster (F : Type) := Ids × Flip.Request F
namespace Raster
variable (a : Raster F)
abbrev len := a.1.1
abbrev map := a.1.2
abbrev mask := a.2.2
abbrev source := a.2.1
def marked := enumerate a.mask a.len
def row (i : ℕ) := tab 0 a.len (fun j => Flip.cell a.source (a.map i) (a.map j))
def matrix := Ledger.index a.marked (fun _ => 0) a.row
def cost := work a.marked.1 a.len

theorem read (b : i < a.len) (g : a.mask i = true) (u : j < a.len) :
    a.matrix i j = Flip.cell a.source (a.map i) (a.map j) := by
  have p := (enumerate_spec a.mask a.len).all _ b g
  rw [matrix,Ledger.index,Ledger.steps_at a.marked _ _ a.marked.1 _ p,row,tab_in _ _ u]

theorem paid_marked (a : ι → Raster F) :
    Paid F a (fun i => (a i).marked) (fun i => (a i).cost) := by
  let y := Fixed.var (F:=F) (X:=Raster F × ℕ)
  let x := Fixed.var (F:=F) (X:=Raster F)
  exact x.fst.fst.enumerate (y.fst.snd.snd.get y.snd) a
    (fun _ => work_budget ..) (fun _ => (work_grid ..).2.1)

end Raster

end

/-! Both the initial enumeration and all dense row writes have scalar cost. -/
theorem Raster.paid (a : ι → Raster F) :
    Paid F a (fun i => (a i).matrix) (fun i => (a i).cost) := by
  let X := Raster F × Ids
  let x := Fixed.var (F:=F) (X:=X)
  let y := Fixed.var (F:=F) (X:=X × ℕ)
  let z := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ)
  let u := fun i => ((a i).len:ℝ)+1
  let g : Budget u := fun _ => by simp [u]
  refine (Paid.input.pair (paid_marked (F:=F) a)).seq
    (pay_uniform (v:=fun t : X => t.1.row) (fun _ => work_budget _ _) x.snd (Fixed.lit 0).empty
      g (fun _ => work_rows _ _) ?_)
  let f := z.fst.fst.fst.fst.snd
  exact y.fst.fst.fst.fst.payTab (.lit 0)
    (Flip.fixed_cell z.fst.fst.fst.snd.fst (f.get z.fst.snd) (f.get z.snd))
    _ (fun _ => by simp [u]) (fun _ => le_add_of_nonneg_right zero_le_one)

def identities (n : ℕ) := tab 0 n id

theorem identities_at (b : i < n) : identities n i = i := tab_in _ id b

def direct (a : Flip.Request F) : Raster F := ((a.1.1,identities a.1.1),a)

theorem paid_direct (x : ι → Flip.Request F) (h : Budget T) (g : ∀ i, ((x i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => direct (x i)) T :=
  (Paid.input.fst.fst.pair (Fixed.left.fst.payTab (.num 0) Fixed.right x h g)).pair Paid.input

/-! Contact rows are queried in the unshifted ambient indexing of the returned board. -/
section
variable {r₀ : Links} {y₀ : Flip.Request F} {board : Flip.Board F}
  {G : Form F (Fin (Ledger.span n) → F)} {H : Form F (Fin m → F)}
  {l₁ : List V} {χ₁ : Fin n → Bool} {χ₂ : Fin (Ledger.span n) → Bool}
  {C : Matrix (Fin n) (Fin n) F}

def contactCall (r₀ : Links) (y₀ : Flip.Request F) (x : Grid F) : Call F :=
  ((y₀.1.1,recoverIndex r₀.1 r₀.2.2,r₀.2.1),y₀.2,(direct y₀).matrix,x)

theorem contact_port (l : Ledger.Carries r₀ e)
    (c : Flip.Correct y₀ (physical G) χ₂ (wholeList e B l₁ Z)) :
    Port (contactCall r₀ y₀ x) e B l₁ Z G := by
  have w : r₀.1 = n := l.size
  have p : y₀.1.1 = Ledger.span n := c.src.size
  refine ⟨⟨p,l.label,?_⟩,⟨r₀.2.2,?_,l.pos⟩,c.mask,?_⟩
  · intro i
    change recoverIndex r₀.1 r₀.2.2 (original n (e i)).val = _
    rw [w,recover_original,l.pos]
  · change recoverIndex r₀.1 r₀.2.2 = _
    rw [w]
  intro i h j
  have a : i.val < y₀.1.1 := p.symm ▸ i.isLt
  have b : j.val < y₀.1.1 := p.symm ▸ j.isLt
  refine ((direct y₀).read a h b).trans ?_
  change Flip.cell y₀.1 (identities _ _) (identities _ _) = _
  rw [identities_at a,identities_at b,c.src.read]

/-! Strict lower requests use the initial alternating matrix restricted to the surviving axes. -/
def sourceRows (m : ℕ) (r₀ : Links) (y₀ : Flip.Request F) : Raster F :=
  ((m,r₀.2.1),y₀)

def ordinaryCall (m : ℕ) (r₀ : Links) (y₀ : Flip.Request F) (x : Grid F) : Call F :=
  ((m,identities m,identities m),y₀.2,(sourceRows m r₀ y₀).matrix,x)

theorem ordinary_port (l : Ledger.Carries r₀ e) (c : Flip.Encodes y₀.1 C χ₁)
    (b : physical H = C.submatrix e e)
    (v : ∀ i : Fin m, y₀.2 i.val = true ↔ i ∈ Δ) :
    LocalPort (ordinaryCall m r₀ y₀ x) Δ H := by
  refine ⟨⟨rfl,fun i => identities_at i.isLt,fun i => identities_at i.isLt⟩,v,?_⟩
  intro i h j
  refine ((sourceRows m r₀ y₀).read i.isLt h j.isLt).trans ?_
  change Flip.cell y₀.1 (r₀.2.1 i.val) (r₀.2.1 j.val) = _
  rw [l.label,l.label,c.read,b]
  rfl

/-! Preparing contact and ordinary coordinates by scalar index arithmetic and table lookup. -/
theorem paid_recovery (a : ι → Links) (v : Budget T)
    (h : ∀ i, (Ledger.span (a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => recoverIndex (a i).1 (a i).2.2) T := by
  let x := Fixed.var (F:=F) (X:=Links)
  let y := Fixed.var (F:=F) (X:=Links × ℕ)
  let i := y.snd
  let n := y.fst.fst
  let j := n.inc n
  simpa only [recoverIndex,indexOf,Ledger.span,decide_eq_true_eq] using
    ((x.fst.inc x.fst).inc x.fst).payTab (.num 0) (y.fst.snd.snd.get
      ((i.lt n).branch i ((i.lt j).branch (i.dec n) (i.dec j)))) a v h

theorem paid_contact (a : ι → Links × Flip.Request F × Grid F) (v : Budget T)
    (h : ∀ i, (Ledger.span (a i).1.1:ℝ) ≤ T i)
    (k : ∀ i, (direct (a i).2.1).cost ≤ T i) :
    Paid F a (fun i => contactCall (a i).1 (a i).2.1 (a i).2.2) T := by
  have e := Paid.input (F:=F) (a:=a) (T:=T)
  have t := e.snd.fst
  have u (i) : ((a i).2.1.1.1:ℝ) ≤ T i := (work_grid _ _).2.1.trans (k i)
  have m := (t.seq (paid_direct _ v u)).seq ((Raster.paid _).mono k)
  have p := e.fst.seq (paid_recovery _ v h)
  exact (t.fst.fst.pair (p.pair e.fst.snd.fst)).pair (t.snd.pair (m.pair e.snd.snd))

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks
