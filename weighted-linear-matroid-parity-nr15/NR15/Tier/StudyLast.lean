import NR15.Tier.StudyStars
/-! Transfer the numerical flat-flag indices directly to physical
labels using a single common price assignment. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Top
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root.DNS.Spine (Stars)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Q : H → Tagged F (Fin N) L} {x : Cabinet F}
  {d : H → Ledger F N L}

variable [Fintype H] [DecidableEq H] [Fintype U]
  (valid : Crown.Valid d R x Q)
  (c : Calendar A τ f pay (Front.paint N x.1.1) R (evalAt N x.1.1.1.2)
    (Front.piles N x) P Set.univ Q)

abbrev row (D : Skew.Family F (Fin N) U) (x : Cabinet F) :=
  dotProductEquiv F _ (eqRow D x.1.1)
abbrev names (d : H → Ledger F N L) := Crown.label d
abbrev cellMap (d : H → Ledger F N L) (R : Hubs D H) := Wedge.extend (F:=F) (Crown.coords d R)

open NR15.Root.Flag (LexNormal Sequence)
variable [Fintype L]

include valid c
theorem transfer {raw : Finset L → Fin N → F} {w : Sequence (Crown.Cells d) F}
    (safe : Safe Q Set.univ)
    (known : Known Q Set.univ (form D x) (row D x) raw)
    (stars : Stars (Crown.table d R x) (Crown.owner d))
    (lex : LexNormal (Crown.table d R x) (Crown.owner d) univ (Crown.trial d R x)
      (Crown.rank d) w)
    {lev : Fin N → ℤ} {y : Finset L → Fin N → F}
    (level : raw = equalPart lev (fun B => ∑ i ∈ B, pay i) y) :
    Published pay raw (names d) w (Subtype.val :
      TF.Index (cellMap d R) w → Fin w.length) := by
  obtain ⟨ι,g⟩ := lex
  let π : indices H → ℕ := fun i => ι ⟨i.val,none⟩
  have u : Function.Injective π := by
    intro i j h
    exact Subtype.ext (congrArg Sigma.fst ((g.order _ _).mp h))
  have v : ∀ i, ι (tip d i) = π i.1 :=
    fun i => (g.order _ _).mpr rfl
  have child : ∀ i : indices H, Box (Q i.val) (R.hub i.val) (empty d i)
      (moves d i) (groups d i) (order d i) := fun i => (valid i.val).1.pack
  exact publish child (c.sound safe) c.labels.1.account (atlas valid c)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) known (fun i => (valid i.val).2)
    stars g u v (fun _ => rfl) level

end NR15.Tier.Study.Top
