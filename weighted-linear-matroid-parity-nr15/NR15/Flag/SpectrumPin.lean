import NR15.Flag.OrderedAbove

/-! A clipped auxiliary pivot suffices in place of the full physical
pivot. Its lower-price terms are invisible to the current trial. -/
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

namespace Shadow
open TF
variable {V : Type} [AddCommGroup V] [Module F V] {B : Wedge.Form F V}
  {E : (Fin N → F) →ₗ[F] V}
  {x y : Fin N → F} {l : H} {b r : ℤ}
local notation "P₀" => Drain.before R p h
local notation "Area" => zone F (grove R k)

variable {x₀ y₀ : Fin N → F} {t w : ℤ}

local notation "α₀" => Drain.before R p h (R.hub k)
local notation "len" => ((Prod.fst (h (R.hub k)) : ℕ) : ℤ)


local notation "head₀" => R.hub k
local notation "A₀" => axis F (R.hub k)


structure Copy (R : Hubs D H) (p s : Fin N → ℤ) (k : H)
    (i : Fin N) (x : Fin N → F) : Prop where
  here : x ∈ Ordered.zone F (grove R k)
  color : solid s (s i) x
  shown : Below p (p i) x (axis F i)

theorem atom_price (p : Fin N → ℤ) (i : Fin N) :
    solid p (p i) (axis F i) := by
  intro j v
  have u : j = i := by_contradiction fun h => v (by simp [axis,h])
  rw [u]

theorem Copy.initial (l : R.ofAxis i = k) : Copy R p s k i (axis F i) :=
  ⟨atom l,atom_price s i,Below.same (atom_price p i)⟩

variable (m : Copy R (Drain.before R p h) s k (R.hub k) y)
    (a : Loaded R s p h P)
include m

omit m in
theorem Copy.pin (z : Layer R p s h P) (k : H) :
    trial z k (axis F (R.hub k)) = 1 := by
  have v : z.L (axis F (R.hub k)) = axis F (R.hub k) := by
    simpa only [back_axis] using (reverse z).1 (axis F (R.hub k))
  have u := (Below.same (atom_price (F:=F) P₀ (R.hub k))).read_le (z:=z) (atom (R.own k))
  rw [u,ite_eq_left rfl,raw,LinearMap.comp_apply,v]
  simp [coord,axis]

theorem Copy.pinned (z : Layer R p s h P) : z.L y head₀ = 1 := by
  have v := m.shown.read_le (z:=z) m.here
  rw [Copy.pin z k,ite_eq_left rfl] at v
  exact v.symm

include a
theorem Copy.cheap (z : Layer R p s h P) (i : Fin N)
    (e : z.L y i ≠ A₀ i) :
    p i + len < α₀ := by
  have u : i ≠ head₀ := by
    intro w
    subst i
    apply e
    rw [m.pinned]
    simp [axis]
  rw [Peel.L,outside _ m.here u] at e
  have h₀ : y i ≠ 0 := fun n => e (by simp [n,axis,u])
  have d := m.shown.bound _ h₀
  have v : P₀ i ≠ α₀ := by
    intro w
    exact e ((m.shown.exact _).trans (ite_eq_left w)).symm
  have l := lower_price a i (k:=k) (zone_iff.mp m.here _ h₀) u
  omega

theorem Copy.risen (z : Layer R p s h P) :
    Copy R p s k head₀ (z.L y) := by
  have u (i : Fin N) (d : i ≠ head₀) (v : z.L y i ≠ 0) : p i + len < α₀ :=
    m.cheap a z i (fun g => v (by rw [g];simp [axis,d]))
  refine ⟨raw_zone z m.here,?_,?_,?_⟩
  · intro i v
    by_cases d : i = head₀
    · rw [d]
    rw [Peel.L,outside _ m.here d] at v
    exact m.color _ v
  · intro i v
    by_cases d : i = head₀
    · rw [d]
    have := u i d v
    rw [upper_price] at this
    omega
  intro i
  by_cases d : i = head₀
  · subst i
    rw [ite_eq_left rfl,m.pinned]
    simp [axis]
  by_cases v : z.L y i = 0
  · simp [axis,d,v]
  have := u i d v
  rw [upper_price] at this
  rw [ite_eq_right (show p i ≠ p head₀ by omega)]
  simp [axis,d]

end Shadow
end NR15.Flag.Ordered

