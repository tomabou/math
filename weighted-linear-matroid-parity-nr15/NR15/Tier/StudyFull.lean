import NR15.Tier.StudyLast
/-! Independence of emitted rows persists under embedding of
the star coordinates. Thus no output position must be tested. -/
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

open NR15.Root.Flag (LexNormal Sequence)

theorem survives {I : Type} [Fintype I] {v : I → Fin N → F} {w : Sequence I F}
    (q : LinearIndependent F v) (l : LinearIndependent F (TF.emitted w))
    (j : Fin w.length) : j ∈ TF.kept (Wedge.extend (F:=F) v) w := by
  have m : Function.Injective (Wedge.extend (F:=F) v) :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp q
  have t : LinearIndependent F (TF.read (Wedge.extend (F:=F) v) w) :=
    l.map' _ (LinearMap.ker_eq_bot.mpr m)
  intro z
  apply linearIndependent_iff_notMem_span.mp t j
  refine (before_le (v:=TF.read (Wedge.extend (F:=F) v) w) (key:=id) (y:=j) ?_) z
  intro i y
  exact Submodule.subset_span ⟨i,⟨Set.mem_univ _,ne_of_lt (show i < j from y)⟩,rfl⟩

variable [Fintype L]
include valid c

theorem all_rows {raw : Finset L → Fin N → F} {w : Sequence (Crown.Cells d) F}
    (safe : Safe Q Set.univ)
    (known : Known Q Set.univ (form D x) (row D x) raw)
    (stars : Stars (Crown.table d R x) (Crown.owner d))
    (lex : LexNormal (Crown.table d R x) (Crown.owner d) univ (Crown.trial d R x)
      (Crown.rank d) w)
    (free : LinearIndependent F (TF.emitted w))
    {lev : Fin N → ℤ} {y : Finset L → Fin N → F}
    (level : raw = equalPart lev (fun B => ∑ i ∈ B, pay i) y) :
    Published pay raw (names d) w id := by
  have z := transfer valid c safe known stars lex level
  let m (j : Fin w.length) : TF.Index (cellMap d R) w :=
    ⟨j,survives (Crown.free valid c) free j⟩
  refine ⟨fun i j h => congrArg Subtype.val (@z.inj (m i) (m j) h),?_,
    fun i => z.dis (m i),fun i => z.short (m i)⟩
  obtain ⟨k,v,b⟩ := z.exact
  refine ⟨k,v,?_⟩
  rw [← b]
  exact Set.Subset.antisymm (by rintro _ ⟨i,rfl⟩; exact ⟨m i,rfl⟩)
    (by rintro _ ⟨i,rfl⟩; exact ⟨i.val,rfl⟩)

end NR15.Tier.Study.Top
