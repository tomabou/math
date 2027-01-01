import FastLDMI.TS2.Probe.Packet

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Probe

open Physical Compress
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m E : ℕ} {d : Fin a → V} {e : Fin n → V}
    {X : Info V K} {p : Place a n m} {z : State a K}
    {s : Slots (Fin n)} {B : Clock.Surface n K} {Y : Matrix (Fin n) (Fin m) K}
    {u : Fin m → Clock.Row a K} {r : Clock.Row a K}
    {o : Local.Desk K}

/-- The matrix and mask arrays at the beginning of a branch command. -/
structure Linked (mode : Bool) (P : Input V K) (C D : V → Prop) (d : Fin a → V)
    (e : Fin n → V) (x : Bed V K) (h : V) (φ : V → K) (L : Matrix V V K)
    (X : Info V K) (p : Place a n m) (z : State a K) : Prop where
  outer : Span D d
  inner : Span C e
  loc : Placement d e x h p
  memory : Models d X z
  ready : Physical.Ready mode P C x L X
  total : (p.slots X e).Total (X.contact x e) (X.probe x e p.root φ)

namespace Linked
variable (v : Linked mode P C D d e x h φ L X p z)
include v

theorem inside : ∀ i, C i → D i := by
  intro i c
  obtain ⟨i,rfl⟩ := v.inner.fill i c
  rw [←v.loc.table]
  exact v.outer.mem _

theorem act (u : V → K) (i : Fin n) :
    (z.grade *ᵥ (u ∘ d)) (p.mark i) = (X.grade.submatrix e e *ᵥ (u ∘ e)) i := by
  let F := fun j => X.grade (e i) j * u j
  have g : ∀ j, ¬C j → F j = 0 := by
    intro j k
    have y := (v.ready.off (e i) (v.inner.mem i) j k).2.2.2
    exact mul_eq_zero_of_left y _
  have w := v.outer.sum F (fun j k => g j (fun t => k (v.inside j t)))
  rw [v.memory.rows]
  simp only [mulVec,dotProduct,submatrix_apply,Function.comp_apply,v.loc.table]
  exact w.trans (v.inner.sum F g).symm

theorem signal : (z.grade *ᵥ source d x h φ) ∘ p.mark = X.probe x e p.root φ := by
  unfold Info.probe
  rw [←v.loc.root,source]
  exact funext (v.act (exactRow x.q (e p.root) φ))

theorem edge (i : Fin n) (j : Fin m) :
    image p d x z j (p.mark i) =
    (X.grade.submatrix e e * cutB e x) i (p.rim j) := by
  let r := fun y => tight x.q x.B y (e (p.rim j))
  have b : calls p d x j = r ∘ d := by ext; simp only [calls,r,Function.comp_apply,v.loc.table]
  rw [image,b,v.act]
  rfl

end Linked

end Probe

end
end FastLDMI.TS2
