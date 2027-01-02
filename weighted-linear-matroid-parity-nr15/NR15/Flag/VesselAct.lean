import NR15.Flag.Vessel
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
    {δ : ℝ} {C : Relay.Solver F}
open Station.Menu

variable {x₀ : Task F} {v₀ : State F} {u : Gift F} {w : Parcel F}
    {y z : ℝ}

def asks (C : Relay.Solver F) (δ : ℝ) : Row (Task F) (Gift F) :=
  fun a u t => ∃ w y, 1 ≤ y ∧ y ≤ t ∧ Cassette.issued C δ (demand a) w y ∧
    black a w = u
def accepts (δ : ℝ) : Row (Task F) (Gift F) :=
  fun a u t => ∃ y, 1 ≤ y ∧ y ≤ t ∧ Hearth.spent δ (bid a) y ∧
    white a (Hearth.endWhite (bid a)) = u
def launch (C : Relay.Solver F) (δ : ℝ) : Row (Task F) (Gift F) :=
  fun a => if pale a then accepts δ a else asks C δ a

def size (w : Parcel F) (t : ℝ) :=
  Cassette.small (ticket w) t ∧
  (↑(Bottom.swatch (card w).1 (card w).2).1.1.1:ℝ) ≤ t
def act (C : Relay.Solver F) (δ : ℝ) : Cascade.Act F (State F) :=
  fun a v t => ∃ u, launch C δ a u t ∧ size (a,u) t ∧ v = save (a,u)

theorem launch_low (e : launch C δ x₀ u y) : 1 ≤ y := by
  unfold launch at e
  split at e
  · obtain ⟨_,v,h,_⟩ := e
    exact v.trans h
  obtain ⟨_,_,v,h,_⟩ := e
  exact v.trans h

theorem wired : Fixed F (view (F:=F)) := by circuit
theorem form : Fixed F (boat (F:=F)) := by
  have h : Fixed F Bool.toNat :=
    (Fixed.var.branch (Fixed.num 1) (Fixed.num 0)).congr (fun x => by cases x <;> rfl)
  exact (show Fixed F (boat (F:=F)) by circuit)
theorem demandFixed : Fixed F (demand (F:=F)) := by
  have h := form (F:=F)
  exact (show Fixed F (demand (F:=F)) by circuit)
theorem bidFixed : Fixed F (bid (F:=F)) := by
  have h := form (F:=F)
  exact (show Fixed F (bid (F:=F)) by circuit)
theorem fixed_black :
    Fixed F (fun w : Task F × Hearth.Seal F × Copper.Reply F => black w.1 w.2) := by
  have h := demandFixed (F:=F)
  exact (show Fixed F (fun w : Task F × Hearth.Seal F × Copper.Reply F => black w.1 w.2) by circuit)
theorem fixed_white :
    Fixed F (fun w : Task F × Hearth.Seal F => white w.1 w.2) := by
  have h := bidFixed (F:=F)
  exact (show Fixed F (fun w : Task F × Hearth.Seal F => white w.1 w.2) by circuit)

end NR15.Flag.Aux.Vessel
