import NR15.Flag.OrderedMatched

/-! On the ascent discard the pivot correction only when the arm
is still strictly more expensive than the pivot at the upper end.
This is the closed-interval form of the physical normalization. -/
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

def adjustAt (z : Layer R p s h P) (k : H) (b : ℤ) (x : Fin N → F) :=
  if b ≤ p (R.hub k) + (h (R.hub k)).1 then raw z k x else 0

def trim (z : Layer R p s h P) (k : H) (b : ℤ) (x : Fin N → F) :=
  z.L x - adjustAt z k b x • axis F (R.hub k)

theorem trim_exact (z : Layer R p s h P) (k : H) :
    back z (trim z k b x) = x - adjustAt z k b x • axis F (R.hub k) := by
  rw [trim,map_sub,map_smul,back_axis,(reverse z).2 _]

theorem trim_zone (z : Layer R p s h P) (u : x ∈ Area) :
    trim z k b x ∈ Area :=
  (zone F (grove R k)).sub_mem (raw_zone z u) ((zone F (grove R k)).smul_mem _ (atom (R.own k)))

theorem trim_at (z : Layer R p s h P) (u : x ∈ Area) (a : i ≠ R.hub k) :
    trim z k b x i = x i := by
  rw [trim,Pi.sub_apply,Peel.L,outside _ u a]
  simp [axis,a]

theorem at_top (z : Layer R p s h P) (m : b ≤ p (R.hub k) + len) :
    trim z k b x (R.hub k) = 0 := by
  rw [trim,adjustAt,ite_eq_left m]
  simp [axis,raw,coord]

theorem pivot_paid (z : Layer R p s h P) (c : Below P₀ b x x₀)
    (a : adjustAt z k b x ≠ 0) : α₀ ≤ b ∧ b ≤ p (R.hub k) + len := by
  unfold adjustAt at a
  split at a
  next t => exact ⟨c.lower a,t⟩
  exact (a rfl).elim

theorem trim_shade (z : Layer R p s h P) (u : x ∈ Area) (m : solid s r x)
    (c : Below P₀ b x x₀) : solid s r (trim z k b x) := by
  intro i g
  by_cases t : i = R.hub k
  · subst i
    apply c.color m (z:=z)
    by_contra! v
    apply g
    rw [trim,Pi.sub_apply,adjustAt,v]
    simp only [ite_self,zero_smul,Pi.zero_apply,sub_zero]
    exact v
  rw [trim_at z u t] at g
  exact m _ g

end Shadow
end NR15.Flag.Ordered
