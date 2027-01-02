import NR53.Passage
import NR53.GateFamily
import NR53.StackRead
import NR53.CapRead

/-! Ordinary gates coexisting with positive old branches. An old part may be shortened and opened. No plain-leaf hypothesis is imposed on the other parts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Stages Wedge
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H}
  {x x' : Cabinet F} {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {f : Fin n → Prop} {m : Fin n → Fin n} {Z : Finset (Fin n)}

def protectedAxes (f : Fin n → Prop) (m : Fin n → Fin n) : Set (Fin n) :=
  {j | ∃ i, f i ∧ (j = i ∨ j = m i)}

structure Portals (R : Hubs D H) (x : Cabinet F) (P : H → FamilyOut F (Fin n))
    (f : Fin n → Prop) (m : Fin n → Fin n) : Prop where
  stack : Stacked R x P
  gates : AllGates D f
  head : ∀ i, f i → R.hub (R.ofAxis i) = i
  single : ∀ i, f i → SingleGate R (R.ofAxis i) (m i)
  free : ∀ i : Fin n, f i → x.1.1.2.1 + x.1.1.1.2 i = 0
  bound : ∀ i, f i → ∀ v, fees R P (axis F i) v → targetPrice x.1.1 ≤ v

namespace Portals
variable (b : Portals R x P f m) (w : Look R x P)
include b

theorem row : eqRow D x.1.1 = D.c := by
  funext i
  by_cases h : f i
  · simp [eqRow,b.free _ h]
  · simp [eqRow,b.gates.offGate _ h]

theorem nonzero (h : f i) : D.c i ≠ 0 := by rw [b.gates.onGate _ h]; exact one_ne_zero

theorem exact (h : f i) :
    (∃ T, (startHubs R x.1.1).success (axis F i) T) ↔
    fees R P (axis F i) (-2*x.1.1.2.1) := by
  have e := b.stack.root
  obtain ⟨q,l⟩ := e.data.mono
  let d : ℤ := -(if q then 1 else -1)
  have a : TestRow (evalAt n x.1.1.1.2) (paint n x.1.1) x.1.1.2.1 d (eqRow D x.1.1) := by
    rw [b.row]
    intro j v
    have w : f j := by by_contra n; exact v (b.gates.offGate _ n)
    exact ⟨b.free j w,by unfold d paint; rw [l j v,neg_add_cancel]⟩
  have z : TestRow (evalAt n x.1.1.1.2) (paint n x.1.1) x.1.1.2.1 d (axis F i) := by
    intro j v
    have ji : j = i := by by_contra e'; exact v (Pi.single_eq_of_ne e' _)
    subst j
    rw [b.row] at a
    exact a i (b.nonzero h)
  have r := root_test (R := startHubs R x.1.1) (P := P) e.priced a z (b.stack.saved.shape paint_odd).real
  change _ ↔ ∃ w k a₀ t, Join P Set.univ w k a₀ t ∧
      tested (matrixForm D.form) (eqRow D x.1.1) (axis F i) a₀ ≠ 0 ∧
      x.1.1.2.1+(x.1.1.2.1+w) = 0 at r
  rw [r,b.row]
  constructor
  · rintro ⟨w,k,a₀,t,c,s,u⟩
    have : w = -2*x.1.1.2.1 := by omega
    subst w
    exact ⟨k,a₀,t,c,s⟩
  · rintro ⟨k,a₀,t,c,s⟩
    exact ⟨_,k,a₀,t,c,s,by omega⟩

theorem trimmed_single (h : f i) :
    SingleGate (startHubs R x.1.1) (R.ofAxis i) (m i) := by
  refine ⟨?_,?_,(b.single i h).only⟩
  · change eqRow D x.1.1 (R.hub (R.ofAxis i)) ≠ 0
    rw [b.row]; exact (b.single i h).input
  · intro j
    change (trimmed D x.1.1.1.2).B (R.hub (R.ofAxis i)) j = 0
    rw [trim_at,(b.single i h).null,ite_self]

theorem no_test (h : f i) (w : Look R x P) :
    (startHubs R x.1.1).Blocks univ (eqRow D x.1.1) (axis F (R.hub (R.ofAxis i))) := by
  rw [b.head i h]
  intro T _ s
  have p := b.bound _ h _ ((b.exact h).mp ⟨T,s⟩)
  unfold targetPrice at p
  have v : 0 < x.1.1.2.2.1 := w.positive
  omega

end Portals

end NR53.Front
