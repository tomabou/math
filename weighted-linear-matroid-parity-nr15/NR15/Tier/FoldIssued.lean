import NR15.Tier.StudyDelivered
import NR15.Tier.StudyCalendar
import NR15.Tier.FoldMount
import NR53.RapidWalk

/-! A registered final history supplies both the label data and
the actual starting matrix for the compressed ledger. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase
open NR53.Phys.Bands
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} {y : Cabinet F × Grid F}
  {σ : ℝ} {k : ℕ}

def tags (t : Stage F) (x : Digit.Frame F) :=
  (partner t.pairs (addr x),scatter 0 t.pairs (addr x) (fun i => i/2))

def mounted (t : Stage F) (x : Digit.Frame F) (a : Mem F) (y : Cabinet F × Grid F) :=
  Fold.Wave.mount (arrival t x a) y.2 (tags t x)

namespace Witness

theorem tags_peer (b : Witness t x) (i : Fin b.n) :
    ∃ j : Fin b.n, (tags t x).1 i.val = j.val ∧ j ≠ i ∧ b.τ.name i = b.τ.name j := by
  refine ⟨(Branched.layout b.τ).peer i,partner_eq b.env.names i,?_,?_⟩
  · obtain ⟨⟨j,l⟩,rfl⟩ := (Terminal.allLegs b.τ).surjective i
    change (Branched.layout b.τ).peer ((Branched.layout b.τ).leg (j,l)) ≠ (Branched.layout b.τ).leg (j,l)
    rw [Layout.peer_leg]
    exact (Branched.layout b.τ).pair.ne (by cases l <;> simp)
  obtain ⟨⟨j,l⟩,rfl⟩ := (Terminal.allLegs b.τ).surjective i
  change b.τ.name ((Branched.layout b.τ).leg (j,l)) = b.τ.name ((Branched.layout b.τ).peer ((Branched.layout b.τ).leg (j,l)))
  rw [Layout.peer_leg]
  change b.τ.name (b.τ.place (.inl j,l)) = b.τ.name (b.τ.place (.inl j,!l))
  simp [Reprice.Task.name]

theorem tags_serial (b : Witness t x) (i : Fin b.n) :
    ∃ j : Fin t.pairs, b.τ.name i = tag t j ∧ (tags t x).2 i.val = j.val := by
  obtain ⟨⟨j,l⟩,rfl⟩ := (Terminal.allLegs b.τ).surjective i
  refine ⟨j,?_,?_⟩
  · change b.τ.name (b.τ.place (.inl j,l)) = Sum.inl j
    simp [Reprice.Task.name]
  exact (written (τ:=b.τ) b.env.names 0 (fun i => i/2) (j,l)).trans (quotient _)

theorem stack_sums (h : b.One a) : Fold.Wave.Sums b.n (arrival t x a) := by
  apply (b.walk a h).sums
  intro i
  exact b.cert.sums i.val (by rw [b.q.filed.length];exact i.isLt)

theorem mounted_ready (h : b.One a) (e : b.Endpoint a) (m : Produced t x a y) :
    (mounted t x a y).Ready (arrival t x a) b.τ (tag t) :=
  Fold.Wave.ready e.d.stack (b.raw e.d.stack (b.history a h))
    (m.stored (fun _ => 0)) (stack_sums h) b.tags_peer b.tags_serial

end Witness
end NR15.Tier.Study
