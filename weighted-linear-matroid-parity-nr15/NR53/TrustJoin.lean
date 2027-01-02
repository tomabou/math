import NR53.TrustRows
import NR53.PortFamily
import NR53.TrustVisit

/-! A real component always has only real children. A protected dummy is never opened or absorbed by a real component. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Phys Wedge Wedge.Recover
variable {F : Type} [Field F] [DecidableEq F] {U H : Type} [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {P : H → FamilyOut F (Fin n)}
  {x x' : Cabinet F} {f : Fin n → Prop} {m : Fin n → Fin n}
  {i j : Fin n} {k : H} {p : ℕ}
  {α : Fin n → Fin p → Prop} {v v' : Inventory F (Fin p) n}
  {Q : H → Tagged F (Fin n) (Fin p)} 
open scoped Classical
namespace Look
variable (w : Look R x P)

section

include w
variable (b : Portals R x P f m)
include b

theorem free_before {a : w.guide.Heads} (t : a ∈ others w.parts f)
    (g : w.guide.boss k = a) : k ∈ others R f := by
  intro y
  change f (R.hub k) at y
  apply t
  change f a.val
  have e : w.guide.stage.pin (R.hub k) = a.val := congrArg Subtype.val g
  rw [b.fixed w y] at e
  exact e ▸ y

theorem free_parent (j : w.peel.Tops) (t : j ∈ others w.peel.hubs f) :
    w.peel.boss j ∈ others w.parts f := by
  intro y
  change f (Wedge.home w.parts j.val) at y
  have z : ¬w.opening (w.parts.ofAxis (Wedge.home w.parts j.val)) :=
    b.no_peel w _ ⟨_,y,Or.inl rfl⟩
  rw [Wedge.home,w.parts.own] at z
  have r := (Released.kept w.peel (i:=j.val) z).1
  exact t (show f j.val from (r.symm.trans j.property) ▸ y)

end

/-! To update the stored forest we need exactly one local table proof per fresh head. All older entries carry through, including children of simultaneous releases. -/
section

include w
variable (b : Portals R x P f m)
include b
variable (m₀ : Loaded R (paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) (fun i => forget (Q i)))
  (a : Badged α v R (paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) (others R f) Q)
include m₀ a

theorem forward
    (fl : Flexible (paint n x.1.1) v)
    (fresh : ∀ j ∈ others w.parts f, w.guide.stage.level j.val = 2 → ¬Save.Fused w.guide j →
      v w.price j.val (w.stored j.val).2.1 {i | w.guide.toHead i = j} (w.guide.stated D.form Q j)) :
    Readable α v (hopBack x) f := by
  have l : Loaded (startHubs R x.1.1) (paint n x.1.1) (evalAt n x.1.1.1.2)
      (piles n x) (fun i => forget (Q i)) := m₀
  apply (Readable.hubs w.next.root.data).mpr
  intro k t
  rw [StepView.newpile w]
  apply Border.returned (v:=v) (α:=α) w.peel fl paint_odd k
  conv => arg 4; rw [w.priced]
  have y := w.free_parent b k t
  exact Badge.border (v:=v) (α:=α) w.guide (w.peel.boss k) D.form l paint_odd w.state.root.priced
    w.state.root.one_color w.state.clean x.1.1.1.1 w.state.root.data.mat w.pos
    (w.safe_at _) fl (fun j g => a _ (w.free_before b y g)) (fresh _ y)

end

end Look

end NR53.Front
