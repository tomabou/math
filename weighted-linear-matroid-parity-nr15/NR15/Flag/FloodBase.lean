import NR15.Flag.FloodTail
import NR15.Flag.SpectrumDisplay
import NR15.Flag.TideBroad
/-! Physical copies at a fixed layer. The same predicate is used
for an entire body, a child or one exposed axis. -/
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


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {m : ℕ} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]



open Shadow
variable {Q₀ : Set (Fin N)} {W : Fin N → Fin N → F}
    {Z : Fin N → F} {t : ℕ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (walk : Pale.Walk x A τ f pay s Y B E)

structure Local (x : Cabinet F) (s : Fin N → ℤ) (g : ℕ) (Q₀ : Set (Fin N))
    (i : Fin N) (Z : Fin N → F) : Prop where
  inside : ∀ j, Z j ≠ 0 → j ∈ Q₀
  shade : solid s (s i) Z
  grade : Below (wageOn N x g) (wageOn N x g i) Z (axis F i)

def Physical (x : Cabinet F) (s : Fin N → ℤ) (g : ℕ) (i : Fin N)
    (W : Fin N → Fin N → F) :=
  ∀ j ∈ Level.cell x g i, Local x s g (Level.cell x g i) j (W j)

theorem Local.axis (m : i ∈ Q₀) : Local x s g Q₀ i (Skew.axis F i) :=
  ⟨fun j e => by
    have u : j = i := by_contradiction fun q => e (by simp [Skew.axis,q])
    exact u.symm ▸ m,atom_price _ _,Below.same (atom_price _ _)⟩

theorem Physical.axis (x : Cabinet F) (s : Fin N → ℤ) (g : ℕ) (i : Fin N) :
    Physical x s g i (Skew.axis F) := fun _ h => Local.axis h

theorem Local.sub (a : Local x s g Q₀ i Z) {Q' : Set (Fin N)} (u : Q₀ ⊆ Q') :
    Local x s g Q' i Z := ⟨fun _ h => u (a.inside _ h),a.shade,a.grade⟩

theorem Shadow.Below.change {b : ℤ} {X X₀ : Fin N → F}
    (c : Below p b X X₀) {u : Fin N → ℤ}
    (e : ∀ i, X i ≠ 0 → p i = u i) : Below u b X X₀ := by
  refine ⟨fun i h => (e _ h).symm.le.trans (c.bound _ h),?_⟩
  intro i
  rw [c.exact]
  by_cases h : X i = 0
  · simp [h]
  rw [e _ h]

variable (b : Slice x g R p h) (active₀ : g ≤ Level.depth x (R.hub k).val)
    {C : Ledger F N L} {X : Fin C.n → Fin N → F}

include b active₀ o sum
theorem Local.in_hub (u : Local x s g (Level.cell x g (R.hub k)) i Z)
    (d : i ∈ Level.cell x g (R.hub k)) :
    Shadow.Copy R p s k i Z := by
  refine ⟨zone_iff.mpr fun j e => (b.agrees active₀).mp (u.inside j e),u.shade,?_⟩
  have e : wageOn N x g i = p i := b.price d.1 sum o
  rw [← e]
  exact u.grade.change (fun j e => b.price (u.inside j e).1 sum o)

theorem Local.from_hub (v : Shadow.Copy R p s k i Z) (d : R.ofAxis i = k) :
    Local x s g (Level.cell x g (R.hub k)) i Z := by
  have h (j : Fin N) (m : Z j ≠ 0) := (b.agrees active₀).mpr (zone_iff.mp v.here j m)
  refine ⟨h,v.color,?_⟩
  rw [wageOn,b.price ((b.agrees active₀).mpr d).1 sum o]
  exact v.shown.change (fun j m => (b.price (h j m).1 sum o).symm)

theorem Under.in_hub (v : Under x g (R.hub k) s C X) :
    Shows R p s k C X :=
  ⟨fun _ => zone_iff.mpr fun j e => (b.agrees active₀).mp (v.loc _ j e),
    v.tint,fun l => (v.price _).change fun j e => b.price (v.loc l j e).1 sum o⟩

theorem Under.from_hub (v : Shows R p s k C X) :
    Under x g (R.hub k) s C X := by
  have h (i) (j : Fin N) (m : X i j ≠ 0) :=
    (b.agrees active₀).mpr (zone_iff.mp (v.here i) j m)
  exact ⟨h,v.hue,fun l => (v.aligned l).change fun j m => (b.price (h l j m).1 sum o).symm⟩

end NR15.Flag.Ordered

