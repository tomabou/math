import NR15.Tier.OAResult
import NR15.Tier.StudyLedger
/-! Numerical M1 input from the terminal capsule. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Top
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root.DNS.Spine (Stars)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N m p h : ℕ}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : Fin m → K} {pay : Fin m → ℤ}
  {Q : H → Tagged F (Fin N) (Fin m)} {x : Cabinet F}
  {d : H → Ledger F N (Fin m)}
variable [Fintype H] [DecidableEq H] [Fintype U]
  (valid : Crown.Valid d R x Q)
  (c : Calendar A τ f pay (Front.paint N x.1.1) R (evalAt N x.1.1.1.2)
    (Front.piles N x) P Set.univ Q)
  (stack : Stacked R x P)
  {e : Crown.Cells d → ℕ} {v : Crown.Output F} {a : ℕ}
  (store : Crown.Stored d R x e v)
local notation "dye" => Crown.ink d R (Front.paint N (Prod.fst (Prod.fst x)))

include valid stack

theorem single :
    ∃ u, MonoRow dye u (Crown.trial d R x) := by
  obtain ⟨b,m⟩ := stack.root.data.mono
  refine ⟨b,?_⟩
  intro i z
  change eqRow D x.1.1 ⬝ᵥ Crown.coords d R i ≠ 0 at z
  by_contra u
  apply z
  apply sum_eq_zero
  intro j _
  by_cases y : Crown.coords d R i j = 0
  · rw [y,mul_zero]
  by_cases o : D.c j = 0
  · simp [eqRow,o]
  apply False.elim
  apply u
  rw [Crown.ink,← Crown.hue valid i j y,Front.paint,m _ o]
  cases b <;> simp

theorem graded : Graded (Crown.table d R x) dye Bool.not := by
  intro i j n
  have z : dye i ≠ dye j := fun m => n (Crown.mono stack valid _ _ m)
  cases l : dye i <;> cases k : dye j <;> simp_all only [ne_eq,not_true_eq_false,
    Bool.not_false,Bool.not_true]

def question (v : Crown.Output F) (a : ℕ) : OA.Input F := (v.1,v.2.1.1,a)

include store in
theorem problem (g : Stars (Crown.table d R x) (Crown.owner d))
    (w : ∀ i, e i < a) :
    OA.Valid (Crown.table d R x) (Crown.owner d) e dye (Crown.trial d R x)
      (Crown.rank d) (question v a) :=
  ⟨store.input,g,graded valid stack,single valid stack,fun i => Nat.zero_le _,
    store.source,store.ordering,w⟩

end NR15.Tier.Study.Top
