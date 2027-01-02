import NR15.Flag.SpectrumAxis
import NR15.Flag.OrderedDisplay

/-! Numerical inputs to a flag step may contain clipped child
pivots. The exact graded coordinates and labels are unchanged. -/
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

namespace Screen

variable [Fintype L] [DecidableEq F]
    {d : ↥(TF.Children z k) → Ledger F N L}
    {W : Cells d → Fin N → F}
    {Z : Fin N → F}
    {r₀ : Report d} {v : Revision r₀} {label : Fin r₀.seq.length → Finset L}
    (saved : Loaded R s p h P)
    (b₀ : (adjustedLedger z k (coords d) r₀.seq v.cols r₀.tint r₀.price label).Valid
      (Recover.restore z.split q z.boss P k) (R.hub k) p s)


structure Ready (d : ↥(TF.Children z k) → Ledger F N L)
    (W : Cells d → Fin N → F) : Prop where
  loc : ∀ j, W j ∈ zone F (grove z.hubs j.1.val)
  shade : ∀ j, solid s (tones d j) (W j)
  grade : ∀ j, Below (Drain.before R p h) (wages d j) (W j) (coords d j)

def read (d : ↥(TF.Children z k) → Ledger F N L) (W : Cells d → Fin N → F) := raw z k ∘ W
def direct (W : Cells d → Fin N → F) (v : Revision r₀) :=
  Wedge.extend (F:=F) W ∘ v.cols
def grow (W : Cells d → Fin N → F) (Z : Fin N → F) (v : Revision r₀)
    (i : Fin r₀.seq.length) := amend z k Z (r₀.price i) (direct W v i)
def correction (W : Cells d → Fin N → F) (v : Revision r₀)
    (i : Fin r₀.seq.length) := adjustAt z k (r₀.price i) (direct W v i)

variable (d₀ : Ready d W) (key : Copy R (Drain.before R p h) s k (R.hub k) Z)

theorem compute (φ : Dual F V) (i : Fin r₀.seq.length) :
    φ ((E.comp (back z)) (grow W Z v i)) =
      (φ ∘ E ∘ W) ⬝ᵥ v.cols i - correction W v i * φ (E Z) := by
  rw [LinearMap.comp_apply,grow,amend_eq,map_sub,map_smul,map_sub,map_smul,smul_eq_mul]
  congr 1
  simp only [direct,Wedge.extend,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,
    Function.comp_apply,dotProduct,smul_eq_mul,mul_comm]

theorem compute_correction (i : Fin r₀.seq.length) :
    correction W v i = if r₀.price i ≤ p head₀ + len then read d W ⬝ᵥ v.cols i else 0 := by
  rw [correction,adjustAt,read,← Atlas.read W (raw z k),pair]
  rfl

include d₀

theorem on_parent (j : Cells d) : W j ∈ Area :=
  individual (fun t h => (z.belongs t).symm.trans
    ((congrArg z.boss h).trans j.1.prop)) (d₀.loc j)

theorem starts (i : Cells d) :
    TF.start d i = if α₀ = wages d i then read d W i else 0 :=
  (d₀.grade i).read_le (z:=z) (on_parent d₀ i)

theorem direct_zone (i : Fin r₀.seq.length) : direct W v i ∈ Area := by
  change (∑ j, v.cols i j • W j) ∈ Area
  exact sum_mem fun j _ => (zone F (grove R k)).smul_mem _ (on_parent d₀ j)

theorem direct_grade (i : Fin r₀.seq.length) :
    Below P₀ (r₀.price i) (direct W v i) (Wedge.extend (coords d) (v.cols i)) :=
  Below.linear d₀.grade (v.fee i)

include saved b₀ key in
theorem shows_grow :
    Shows R p s k (adjustedLedger z k (coords d) r₀.seq v.cols r₀.tint r₀.price label)
      (grow W Z v) := by
  refine ⟨fun i => amend_zone key (direct_zone d₀ i) z,?_,?_⟩
  · intro j
    exact amend_color key saved (direct_zone d₀ j) (direct_grade d₀ j) z
      (lift_solid d₀.shade (v.hue j))
  intro j
  exact amend_above key saved (direct_zone d₀ j) (direct_grade d₀ j) z (b₀.pack.free (some j))

theorem interval (i : Fin r₀.seq.length) (m : correction W v i ≠ 0) :
    α₀ ≤ r₀.price i ∧ r₀.price i ≤ p head₀ + len :=
  pivot_paid z (direct_grade d₀ i) m

end Screen
end Shadow
end NR15.Flag.Ordered

