import NR15.Flag.RibbonAccept
import NR15.Flag.AuxRetire
/-! An actual side reading preceding an old arm remains
strictly earlier after a white layer. -/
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

variable (unique : Function.Injective (zoneOf (seed:=unit d) (m:=b)))
  (order : Function.Injective π)
  (low : ∀ i, π b ≤ π i)
  (size : n ≤ #(Ledger.arms R k))


open NR15.Flag.Pf.Tag.Setting
namespace Agenda

theorem improves (i : Fin (d b).n) (j : Wing d b)
    (t : TF.index d b j < i)
    (r : SideChoice (unit d) b) :
    Wins π (stamp d) (g.path (g.main i)) (slot (unit d) b j r) := by
  rw [g.origin_at,g.central,g.retain]
  refine ⟨b,?_,?_⟩
  · rw [slot_at,TF.represent,Pale.index,merge_main]
    change (d b).n-i.val < (d b).n-(TF.index d b j).val
    omega
  intro k h
  rw [twin_zero _ _ (show k ≠ b from fun e => h.ne (congrArg π e.symm))]
  cases slot (unit d) b j r k with
  | none => exact Or.inl rfl
  | some j =>
    right
    change 0 < (d k).n - j.val
    omega

theorem subprior (i : Fin (d b).n) :
    high F (top d ∘ g.path) token (g.main i) ≤
      g.result.prior (g.main i) := by
  apply span_le.mpr
  rintro _ ⟨j,e,rfl⟩
  exact subset_span ⟨j,Pale.earlier.mp e,rfl⟩

local notation "A₀" => (owner (unit d) ∘ small (unit d) b)
local notation "Q₀" => (wings (unit d) (faces d) b)
local notation "J₀" => (cores (unit d) (faces d) b)

def room
    (u : Trace F (Wins π (stamp d)) (top d) g.path (top d ∘ g.path) token)
    (i : Fin (d b).n) :
    Position A₀ z.hubs.hub Q₀ (trial z k) (z.hubs.hub b.val) J₀ (contact z) where
  old := {j | TF.index d b j < i}
  initial := (g.result.prior (g.main i)).comap z.L₀
  earlier := by
    intro j v h
    have y := g.improves i j v h
    have r := g.subprior i (u.upper _ _ y y.ne)
    rw [top,Function.comp_apply,raw,full_side] at r
    exact r

theorem room_input
    (u : Trace F (Wins π (stamp d)) (top d) g.path (top d ∘ g.path) token)
    (i : Fin (d b).n) :
    (d b).prior i ≤ (g.room u i).input := by
  apply span_le.mpr
  rintro _ ⟨j,h,rfl⟩
  exact subset_span ⟨TF.pick d b j,h,rfl⟩

end Agenda
end Pale
end NR15.Flag.Ordered

