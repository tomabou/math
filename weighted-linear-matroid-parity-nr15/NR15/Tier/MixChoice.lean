import NR15.Tier.MixLocal
import NR15.Tier.MixSlot
/-! Use flip counts for small stars and the ordered flag priority
for the remaining stars. Both dictionaries realize the same raw
responses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace Hybrid
variable (b : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α)


def o (i : b.J) : b.Y α β i :=
  if g : b.Big i then (switch α β g).symm none else b.a.d.o α β i
def vector (i : b.J) : b.Y α β i → Fin b.n → F :=
  if g : b.Big i then Row.column b.old i ∘ switch α β g else b.a.d.v α β i
def labels (i : b.J) : b.Y α β i → Selection b.a.d.t.pairs :=
  if g : b.Big i then Row.group b.old i ∘ switch α β g else b.a.d.labels α β i
def rank (i : b.J) : b.Y α β i → ℕ :=
  if g : b.Big i then Row.order b.old i ∘ switch α β g else b.a.d.rank α β i

theorem ordered :
    Candidates b.a.d.O b.a.d.raw (Row.blank b.old) (Row.column b.old)
      (Row.group b.old) (Row.order b.old) :=
  NR15.Flag.Ordered.candidates b.cal (Calendar.labels b.reg).1.account
    (fun i => (b.valid i).pack)

theorem chosen :
    Candidates b.a.d.O b.a.d.raw (b.o α β) (b.vector α β)
      (b.labels α β) (b.rank α β) := by
  apply combine
  intro i
  by_cases g : b.Big i
  · rw [o,vector,labels,rank,dite_eq_left g,dite_eq_left g,dite_eq_left g,dite_eq_left g]
    exact (per_star b.ordered i).reindex (switch α β g)
  rw [o,vector,labels,rank,dite_eq_right g,dite_eq_right g,dite_eq_right g,dite_eq_right g]
  exact per_star (b.a.d.candidates α β).choose_spec i

theorem empty (i : b.J) (y : b.Y α β i) : b.labels α β i y = ∅ ↔ b.o α β i = y := by
  refine ⟨fun h => ((b.chosen α β).real i y h).symm,?_⟩
  rintro rfl
  by_cases g : b.Big i
  · rw [labels,o,dite_eq_left g,dite_eq_left g,Function.comp_apply,Equiv.apply_symm_apply]
    rfl
  rw [labels,o,dite_eq_right g,dite_eq_right g]
  exact (b.a.d.label_blank α β i _).mpr rfl

theorem big_v {i : b.J} (g : b.Big i) (y : b.Y α β i) (u : b.o α β i ≠ y) :
    b.vector α β i y = b.raw (b.a.d.slot α β i y) := by
  rw [vector,dite_eq_left g,Function.comp_apply,← switched α β g]
  cases e : switch α β g y with
  | none =>
    have : b.o α β i = y := by rw [o,dite_eq_left g,← e,Equiv.symm_apply_apply]
    exact (u this).elim
  | some j => exact (b.shown.vector i g j).symm

theorem big_o {i : b.J} (g : b.Big i) :
    b.a.d.slot α β i (b.o α β i) = pivot i := by
  rw [← switched α β g,o,dite_eq_left g,Equiv.apply_symm_apply]
  rfl

end Hybrid
end NR15.Tier.Market

