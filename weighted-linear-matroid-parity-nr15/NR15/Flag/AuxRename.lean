import NR15.Flag.AuxInternal

/-! Pulling a vector through a physical renumbering only uses
injectivity when the vector is restricted to the surviving axes. -/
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

variable {M : ℕ} {σ : Fin N → Fin M} {Z : Set (Fin N)}
    {w : Fin N → F}

def send (F : Type) [Field F] (σ : Fin N → Fin M) :=
  Wedge.extend (F:=F) (fun i => axis F (σ i))

@[simp] theorem send_axis (σ : Fin N → Fin M) (i : Fin N) :
    send F σ (axis F i) = axis F (σ i) := extend_axis _ _

theorem send_at (u : Set.InjOn σ Z) (l : w ∈ zone F Z) (t : i ∈ Z) :
    send F σ w (σ i) = w i := by
  change embed σ w (σ i) = _
  rw [embed,Finset.sum_apply,sum_eq_single i]
  · simp [axis]
  · intro j _ h
    by_cases n : w j = 0
    · simp [n]
    have e : σ i ≠ σ j := fun o => h (u t (zone_iff.mp l _ n) o).symm
    simp [axis,e]
  simp

theorem send_zone (σ : Fin N → Fin M) (l : w ∈ zone F Z) :
    send F σ w ∈ zone F (σ '' Z) := by
  refine (show zone F Z ≤ (zone F (σ '' Z)).comap (send F σ) from ?_) l
  apply TF.zone_le
  intro i u
  rw [Submodule.mem_comap,send_axis]
  exact atom ⟨i,u,rfl⟩

theorem localized {V : Type} [AddCommGroup V] [Module F V]
    {A B : (Fin N → F) →ₗ[F] V}
    (l : w ∈ zone F Z) (e : ∀ i ∈ Z, A (axis F i) = B (axis F i)) :
    A w = B w := by
  rw [← sub_eq_zero,← LinearMap.sub_apply,← LinearMap.mem_ker]
  refine (show zone F Z ≤ LinearMap.ker (A - B) from ?_) l
  apply TF.zone_le
  intro i u
  rw [LinearMap.mem_ker,LinearMap.sub_apply,e i u,sub_self]

theorem localized₂ {A B : Form F (Fin N → F)} {v : Fin N → F}
    (l : w ∈ zone F Z) (r : v ∈ zone F Z)
    (e : ∀ i ∈ Z, ∀ j ∈ Z, A.val (axis F i) (axis F j) = B.val (axis F i) (axis F j)) :
    A.val w v = B.val w v := by
  apply localized r
  intro j u
  rw [A.skew,B.skew,localized l (e j u)]

end NR15.Flag.Aux
