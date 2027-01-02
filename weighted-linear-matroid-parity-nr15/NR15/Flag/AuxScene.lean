import NR15.Flag.IvoryPath

/-! A reusable scene at an active node. The proof does not rely
on the choice of types in a particular peeling calendar. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ} {b : Node M}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']

structure Scene (x : Cabinet F) (A : Matrix (Fin N) (Fin N) F)
    (τ : Reprice.Task K N) (f : L → K) (pay : L → ℤ)
    (Y : Publication F N L) (g : ℕ) (T : Set H)
    (z : Layer R p s h P) (q : z.Tops → Tagged F (Fin N) L)
    (k : H) (d : ChildrenAt z k → Ledger F N L) : Prop where
  calendar : Release x A τ f pay Y g T z q
  here : k ∈ T
  positive : g < Level.depth x (R.hub k).val
  binary : ∀ i, s i = 1 ∨ s i = -1
  own : Level.Own x N
  sums : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val)
  ledger : ∀ i, AtCell x Y s (g+1) (childAt z k i) (d i)

namespace Scene
variable (r : Scene x A τ f pay Y g T z q k d)
include r

theorem below : Follows x (R.hub k,g) z k :=
  follows r.calendar r.positive r.own r.sums

theorem active : Drain.active R h k := by
  rw [← R.own k]
  exact (r.calendar.slice.active r.calendar.data _).mpr r.positive

theorem child (i : ChildrenAt z k) :
    (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s ∧
      (d i).Ranked (q i.val) (z.hubs.hub i.val) :=
  (r.ledger i).retrieve r.own r.sums r.calendar.outer r.calendar.next

theorem good (i : ChildrenAt z k) :
    (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s :=
  (r.child i).1

theorem ranks (i : ChildrenAt z k) :
    (d i).Ranked (q i.val) (z.hubs.hub i.val) := (r.child i).2

theorem work : Work d :=
  Calendar.admissible r.calendar.data r.calendar.active r.calendar.calendar
    r.calendar.safe r.here r.good

theorem inside (i : Cells d) : coords d i ∈ zone F (grove R k) :=
  Shadow.zone_cell r.good r.calendar.data.odd r.calendar.calendar.labels.1.forgetful i

end Scene
end NR15.Flag.Aux
