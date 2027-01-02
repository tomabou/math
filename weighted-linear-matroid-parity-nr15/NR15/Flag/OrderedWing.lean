import NR15.Flag.OrderedPrimary

/-! A heavy arm has a physical index, a rank among arms, and a
price to carry along its lifetime. Its index is strictly increasing
in the priority order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open Pf.Tag.Setting
namespace TF
variable [Fintype L] [DecidableEq F]
    (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k))

abbrev Wing (d : ↥(TF.Children z k) → Ledger F N L) (b : ↥(TF.Children z k)) :=
  Pick (unit d) b

def index : Wing d b → Fin (d b).n
  | ⟨none,h⟩ => False.elim (h rfl)
  | ⟨some j,_⟩ => j

def pick (i : Fin (d b).n) : Wing d b := ⟨some i,by simp [unit]⟩
def pole := address d ∘ big (unit d) b
def ordinal := position (unit d) (stamp d) b
def grade := (d b).price ∘ index d b

theorem represent (i : Wing d b) : i.val = some (index d b i) := by
  rcases i with ⟨_|_,e⟩
  · exact (e rfl).elim
  rfl

theorem pick_index (i : Wing d b) : pick d b (index d b i) = i :=
  Subtype.ext (represent d b i).symm

theorem wing_lt (i j : Wing d b) : ordinal d b i < ordinal d b j ↔ index d b i < index d b j := by
  unfold ordinal
  rw [prior_iff,represent d b j,represent d b i]
  change (d b).n - (index d b j).val < (d b).n - (index d b i).val ↔ _
  omega

theorem grade_eq (i : Wing d b) : grade d b i = wages d (pole d b i) := by
  rcases i with ⟨_|_,e⟩
  · exact (e rfl).elim
  rfl

theorem core_eq (i : Wing d b) :
    cores (unit d) (faces d) b i = (d b).column (index d b i) := by
  rcases i with ⟨_|_,e⟩
  · exact (e rfl).elim
  rfl

theorem wing_prior (i : Wing d b) :
    high F (faces d b) (stamp d b) i.val = (d b).prior (index d b i) := by
  rw [represent]
  exact Ledger.prior_eq _ _

theorem grade_unique (good : (d b).Valid (q b.val) (z.hubs.hub b.val) (Drain.before R p h) s)
    {u : Wing d b → ℤ} (v : ∀ i, solid (Drain.before R p h) (u i)
      (cores (unit d) (faces d) b i)) : u = grade d b := by
  funext i
  have e := v i
  rw [core_eq] at e
  obtain ⟨j,n⟩ := Function.ne_iff.mp (Ledger.Valid.nonzero (R:=z.hubs) (Q:=q) good (index d b i))
  exact (e j n).symm.trans (good.prices _ _ n)

end TF
end NR15.Flag.Ordered
