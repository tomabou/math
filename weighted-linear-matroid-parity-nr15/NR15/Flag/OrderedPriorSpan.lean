import NR15.Flag.OrderedTF

/-! Raw prefix of local transfer forms, before projection and
deletion of dependent columns. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I V A : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  [AddCommGroup V] [Module F V]
  {h : I → I} {ρ : I → ℕ} {w : Sequence I F}
  {R : Menu I F} {rel : A → A → Prop} {raw : A → V}
  {embed : (I → F) →ₗ[F] V} {encode : A → Finset I}
  {x : Dual F V} {i j : Fin w.length}


def priorSpan (w : Sequence I F) (i : Fin w.length) :=
  before F (fun j => (w.get j).1) id i

theorem past (i : Index embed w) :
    high F (cols embed w) (rank embed w) i = (priorSpan w i.val).map embed := by
  have e : {j : Index embed w | rank embed w i < rank embed w j} =
      {j : Index embed w | id j.val < id i.val} :=
    Set.ext fun _ => reverse_lt
  rw [high,e]
  apply ((copied (embed:=embed) (w:=w)).same i.val).symm.trans
  unfold priorSpan before
  rw [map_span,Set.image_image]
  rfl

theorem antecedent (k : Function.Injective embed) (i : Index embed w) (y : I → F) :
    embed y ∈ high F (cols embed w) (rank embed w) i ↔ y ∈ priorSpan w i.val := by
  rw [past]
  constructor
  · rintro ⟨x,b,m⟩
    exact k m ▸ b
  exact fun t => mem_map_of_mem t

theorem scales (k : Function.Injective embed) (i : Index embed w) (y z : I → F) :
    Leads (high F (cols embed w) (rank embed w) i) (embed y) (embed z) ↔
      Leads (priorSpan w i.val) y z := by
  unfold Leads
  simp_rw [← map_smul,← map_sub,antecedent k]

end NR15.Flag.Ordered.TF

