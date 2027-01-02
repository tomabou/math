import NR15.Flag.LaceWeave
import NR15.Flag.PaleBatchRead
/-! Two physical terms and a live pivot reading are sufficient
for the creation of each fresh white arm, even if the arm
crosses many same-pivot layers during its formation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Lace
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Aux.Sluice NR15.Flag.Aux.Crossing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {d : Mem (Event F)}

variable {N K : ℕ} {s : Fin N → ℤ} {c : Bool}
    {D : Mem (Sluice.Entry F)} {uid : Fin N → ℕ} {Z : ℕ → Beam.Surface F N}
    {J : ℕ → Fin N} {Ψ : ℕ → Module.Dual F (Fin N → F)} {x : Source F}

open Ordered

def relayAt (F : Type) [Field F] (i : ℕ) : Item F := ((1,i),(0,0),0,0)

def pair (a : Mem ℕ) (e : Entry F) (w : Pale.Batch.Fix F) : Item F :=
  ((w.1.1,a w.2.2),(-w.1.2,a w.2.1),
    w.1.2*e.2.2.2 (a w.2.1) - w.1.1*e.2.2.2 (a w.2.2),e.2.2.1)

theorem eval_alias (A P : Mem F) : eval (relayAt F i) A P = A i := by simp [eval,relayAt]

variable {A P : Mem F} {a b : Fin N} {M : Mem ℕ} {e : Entry F}
    {g : Pale.Batch.Fix F} {φ : Module.Dual F (Fin N → F)}
    {Z₀ Z₁ : Beam.Surface F N} {q₀ : Fin N}

theorem eval_pair (p : Beam.Phase uid Z₀ Z₁ e q₀)
    (lo : a ∈ Z₀.dom) (hi : b ∈ Z₀.dom)
    (s₀ : M g.2.1 = uid a) (s₁ : M g.2.2 = uid b)
    (u : A (uid a) = φ (Z₀.atRow a))
    (v : A (uid b) = φ (Z₀.atRow b))
    (w : P e.2.2.1 = φ (Z₀.atRow q₀)) :
    eval (pair M e g) A P =
      φ (g.1.1 • Z₁.atRow b - g.1.2 • Z₁.atRow a) := by
  simp only [eval,pair,s₀,s₁,u,v,w,p.value a lo,p.value b hi,map_smul,map_sub,smul_eq_mul]
  ring

theorem alias_fixed :
    Fixed F (fun i : ℕ => relayAt F i) := by circuit

theorem pair_fixed :
    Fixed F (fun y : (Mem ℕ × Entry F) × Pale.Batch.Fix F => pair y.1.1 y.1.2 y.2) := by circuit

namespace View
variable (y : View s uid n D Z J o K r x Ψ)
include y

theorem sensor (h : t < depth x.1.1) (q : j ∈ Tile.names (cols x.1.1))
    (free : label x.1.1 t ∉ Tile.names x.2.1) :
    setup (page x) j (label x.1.1 t) =
      Beam.probe s x.1.2.1 (Ψ j) ((Z (o+t)).atRow (J (o+t))) := by
  rw [setup_off (v:=page x) free]
  exact y.pin h q

theorem origin (q : j ∈ Tile.names (cols x.1.1))
    (u : a ∈ (Z o).dom) (h : Beam.want s x.1.2.1 a) :
    lower (page x) j (uid a) = Beam.probe s x.1.2.1 (Ψ j) ((Z o).atRow a) := by
  have e : o ≤ n := (Nat.le_add_right ..).trans y.window.enough
  rw [y.supply _ q _ u h,Beam.same (y.window.full.colored o e _ u) h]

theorem alias_at (q : j ∈ Tile.names (cols x.1.1)) (w : i ∈ Tile.names x.2.1)
    (p : x.2.2 i = relayAt F (uid a)) (u : a ∈ (Z o).dom) (h : Beam.want s x.1.2.1 a) :
    setup (page x) j i = Beam.probe s x.1.2.1 (Ψ j) ((Z o).atRow a) := by
  rw [setup_on (v:=page x) q w]
  change eval (x.2.2 i) _ _ = _
  rw [p,eval_alias,y.origin q u h]

end View
end NR15.Flag.Aux.Lace

