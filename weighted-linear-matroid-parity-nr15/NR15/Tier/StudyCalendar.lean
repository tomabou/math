import NR15.Tier.StudyClosed
import NR15.Flag.OrderedCrown

/-! Retain exactly the labels determined by the physical sequence
used in the flag computation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Phys.Drain NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Wedge.Recover
open NR15.Root.Tags NR15.Flag.Ordered

variable {F : Type} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
  {p s : Fin n → ℤ} {h : Fin n → Pile F}
  {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {K L : Type} [DecidableEq L] {τ : Reprice.Task K n} {f : L → K}
  {T : Set H} {pay : L → ℤ}
  {Q : H → Tagged F (Fin n) L} {u : Fin n → Fin n → F}

theorem on_calendar [hu : Fintype U] (c : Calendar A τ f pay s R p h P T Q) (a : Alt A)
    (v : View A (Recording.label τ) h (Wedge.home R) D.B u) :
    Origin.Physical a τ f R T u Q := by
  revert v
  revert hu
  induction c generalizing u with
  | leaf g b => intro hu y;exact Origin.base g b a y
  | panel g _ z l ih =>
    intro hu y
    obtain ⟨v',w,e⟩ := Released.withMap z (Drain.parent y) g.clean
    exact Origin.Physical.lift l.labels.1 e (ih w)

variable [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F}

namespace Witness.Endpoint
variable (e : b.Endpoint a)

def Registered :=
  Calendar b.A b.τ (tag t) (due t x) (Front.paint b.n (arrival t x a).1.1)
    e.d.R (evalAt b.n (arrival t x a).1.1.1.2) (piles b.n (arrival t x a))
    e.d.P Set.univ e.Q

theorem register (m : b.One a) :
    ∃ e : b.Endpoint a, e.Registered := by
  obtain ⟨v⟩ := b.arrived a m
  obtain ⟨Y,c⟩ := calendar (b.raw v.d.stack (b.history a m))
  exact ⟨⟨v.d,Y,c.labels.1,c.labels.2,Study.on_calendar c b.q.base.alt v.d.view,v.source,v.rows⟩,c⟩

theorem safe : Tree.Safe e.Q Set.univ := by
  rintro k h J j y ⟨w,r,z,d⟩
  by_contra n
  have m := Real e.known.forgetful d
  have t_ex := (((e.d.stack.saved.shape paint_odd).real k).bound m).1
  have s := t_ex.scalar.2
  have u : Use e.Q Set.univ J w r z y := by simpa using Use.take h d (.empty _)
  split at s
  · have l := (e.d.stack.saved k).place m
    have q : NonsingularOn b.A (Drain.scope b.τ (tag t) J ∅) := by
      refine e.known.test (Z:=∅) (by simp) ⟨_,⟨_,_,u⟩,?_⟩
      rw [fixedAxes,toList_empty,Wedge.word,one_mul]
      rw [Front.no_contact l (A:=matrixForm e.d.D.form) (by
        intro i p j g;rw [matrix_at];exact e.d.stack.clean i j (Eq.trans p (Eq.symm g)))]
      rwa [← s]
    have z₀ := b.positive j q
    have y₀ : w = charge t x J := (u.priced e.known.account.price e.known.account.dis).2
    omega
  exact n s

end Witness.Endpoint
end NR15.Tier.Study
