import NR15.Flag.IvoryAgenda

/-! A retained white attachment. The certificate is indexed by
the actual calendar so it also supports later marked passages. -/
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



namespace Ivory
open NR15.Flag.Ordered.Pale
variable [Fintype U] [Fintype U'] {I : ChildrenAt z k ≃ ChildrenAt z' k'} {u : ChildrenAt z k}
  (same : ∀ i, Cloned σ (d i) (d' (I i)))

variable {n : ℕ} {π : ChildrenAt z k → ℕ}

structure Stable (_q : z.Tops → Tagged F (Fin N) L)
    (d : ChildrenAt z k → Ledger F N L) (u : ChildrenAt z k)
    (r : Agenda d u π n) : Prop where
  tail : ∀ i, r.result.column (r.main i) = (d u).column i
  left : ∀ j, r.result.column (r.left j) = col (lo j) (hi j) (a₁ j) (a₂ j) (r.old (r.left j))
  right : ∀ j, r.result.column (r.right j) = col (lo j) (hi j) (a₁ j) (a₂ j) (r.old (r.right j))

theorem stable (e : Release x A τ f pay Y g T z q) (m : k ∈ T)
    (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
    (ret : z.hubs.hub u.val = R.hub k)
    (white : ∀ i : ChildrenAt z k, i ≠ u → ∀ j, z.hubs.ofAxis j = i.val → s j = -1)
    (r : Agenda d u π n) : Stable q d u r :=
  ⟨r.tail e.data e.active e.calendar e.safe m good ret,
    r.first e.data e.active e.calendar e.safe m good ret white,
    r.second e.data e.active e.calendar e.safe m good ret white⟩

variable {same} (m₀ : Mirror d d' u same)
    (tiny : ∀ i : ChildrenAt z k, i ≠ u → (d i).n = 1)
    {r : Agenda d u π n}
    (p₀ : Stable q d u r)
    (q₀ : Stable q' d' (I u) (refit m₀ tiny r))

include m₀ tiny p₀ q₀ in
theorem cloned : Cloned σ r.result (refit m₀ tiny r).result := by
  refine ⟨rfl,?_⟩
  change ∀ i j : Fin n, i.val = j.val → _
  intro i j eq
  have h : j = i := Fin.ext eq.symm
  subst j
  rcases r.all i with ⟨l,rfl⟩|⟨j,v⟩
  · rw [p₀.tail]
    exact (q₀.tail (finCongr (same u).width l)).trans ((same u).atIdx l _ rfl)
  let v₀ := cross same tiny j
  have z₀ : (refit m₀ tiny r).left v₀ = r.left j := congrArg r.left
    ((cross same tiny).symm_apply_apply _)
  have z₁ : (refit m₀ tiny r).right v₀ = r.right j := congrArg r.right
    ((cross same tiny).symm_apply_apply _)
  rcases v with rfl|rfl
  · rw [p₀.left,← z₀,q₀.left,z₀]
    exact m₀.twin _ _
  rw [p₀.right,← z₁,q₀.right,z₁]
  exact m₀.twin _ _

end Ivory
end NR15.Flag.Aux
