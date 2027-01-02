import NR15.Contact.Crop

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}

def order (y : Request F) : Move F :=
  let z := copy y
  (z.1.1.1,z.2.2,z.1.label)

def pos (y : Request F) := (copy y).1.pos
def address (y : Request F) := (copy y).1.label
def size (y : Request F) := (copy y).1.width
def rows (y : Request F) := (copy y).1.rows
def silence (y : Request F) := (copy y).2.2
def result (y : Request F) := readable (size y) (convert (refresh y)).2.1

structure Relabel (y : Request F) (a : Layout p S n)
    (s : Fin n → Bool) (C : Matrix (Fin n) (Fin n) F) (e : Fin (size y) ↪ Fin n) : Prop where
  outputs : Copy C (result y) e (silence y) (address y) (rows y) s
  back : ∀ j, pos y (e j).val = j.val
  real : ∀ j ∈ Set.range a.leg, ∃ i : Fin (size y), e i = j ∧ silence y i.val = 0

theorem locate {y : Request F} {f : Ordinary.Name p S × Bool ↪ Fin n}
    (w : Fin p → ℤ) (J : Selection p)
    (b : Flip.Encodes y.2.1.1 C s) (o : Locates y.1 a f) :
    ∃ e, Relabel y a s C e := by
  obtain ⟨e,g,r⟩ := o.inside y.2.1.1.2.1
  obtain ⟨τ,u,_⟩ := renamed w J r
  have k := o.mark (F:=F) g u
  have t : Assign (copy y).1.1 e s := by
    rw [← (show (fun i : Fin n => y.2.1.1.2.1 i.val) = s from funext b.color)]
    exact g
  refine ⟨e,copied (v:=(copy y).2.1) (f:=(copy y).1) b t k,t.pos,?_⟩
  intro j h
  exact survives (o.maps u) k h

def actual (y : Branched.Sheet F) := readable (size (sent y)) (resume y).1.2.1

theorem actual_eq (y : Branched.Sheet F) : actual y = result (sent y) := by
  change readable _ (convert (refolded (copy (sent y)) (clips y))).2.1 = _
  rw [refolded_eq];rfl

theorem shape (y : Branched.Sheet F) :
    (resume y).1.1.1.1.1.1.1 = size (sent y) ∧
    (resume y).1.1.1.1.1.1.2 = rows (sent y) := by
  change (refolded (copy (sent y)) (clips y)).1.width = _ ∧
    (refolded (copy (sent y)) (clips y)).1.rows = _
  rw [refolded_eq]
  exact ⟨rfl,rfl⟩


end NR15.Contact
