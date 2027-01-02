import NR15.Flag.PaleSpace

/-! Delete the retained hub once. Off-hub grades all translate by
the same length along a fixed-stamp interval. -/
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
variable {u n : ℕ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

open TF
namespace Pale
variable [Fintype U] {d : ↥(TF.Children z k) → Ledger F N L}
    (a : Data A τ f pay R p s h P T)
    (e : ∃ i, (h i).2.1 ≠ 0)
    (c : Calendar A τ f pay s z.hubs (Drain.before R p h) z.pile z.parts (z.boss ⁻¹' T) q)
    (safe : Safe (Recover.restore z.split q z.boss P) T)
    (m : k ∈ T)
    (seen : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)



variable [Fintype L]

variable [DecidableEq F] (valid : ∀ i, (d i).Ranked (q i.val) (z.hubs.hub i.val))



variable {b : ↥(Children z k)} (retain : z.hubs.hub b.val = R.hub k)
    (plain : ∀ t : ↥(Children z k), t ≠ b → ∀ i, z.hubs.ofAxis i = t.val → s i = -1)
    (binary : ∀ i, s i = 1 ∨ s i = -1)

local notation "M" => removeStem F (Hubs.hub R k)
local notation "J" => axis F (Hubs.hub R k)
local notation "f₁" => trial z k
local notation "A₁" => contact z
local notation "origin" => Pale.index (unit d) b

variable {π : ↥(Children z k) → ℕ} (g : Agenda d b π n)

local notation "p₀" => Drain.before R p h

theorem masked {x y : Fin N → F} {v : ℤ} (t : Shadow.Below (Drain.before R p h) v x y)
    (u : x ∈ zone F (grove R k)) (r : y (R.hub k) = 0)
    (w : Loaded R s p h P) :
    Shadow.Below p (v - (h (R.hub k)).1) (M x) y := by
  have bump (i : Fin N) (g : x i ≠ 0) (d : i ≠ R.hub k) : p₀ i = p i + (h (R.hub k)).1 :=
    lower_price w i (zone_iff.mp u i g) d
  constructor
  · intro i h
    rw [removeStem,bit] at h
    split at h
    next e => exact (by
      have m := t.bound i h
      rw [bump i h e] at m
      omega)
    exact (h rfl).elim
  intro i
  by_cases n : i = R.hub k
  · subst i
    simp [removeStem,bit,r]
  rw [removeStem,bit,ite_eq_left (show i ∈ {j | j ≠ R.hub k} from n),t.exact]
  by_cases v₀ : x i = 0
  · simp [v₀]
  rw [bump i v₀ n]
  simp only [eq_sub_iff_add_eq]
end Pale
end NR15.Flag.Ordered
