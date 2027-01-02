import NR15.Flag.OrderedShows

/-! Simultaneously maintain a displayed and an exact basis. The
displayed column needs just one physical pivot update, within the
closed price interval, after the local homogeneous circuit. -/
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

variable [Fintype L] [DecidableEq F]
  {d : ↥(TF.Children z k) → Ledger F N L}
  {X : ∀ i, Fin (d i).n → Fin N → F}

variable (showing : ∀ i, Shows z.hubs (Drain.before R p h) s i.val (d i) (X i))
  {r₀ : Report d} {v : Revision r₀} {label : Fin r₀.seq.length → Finset L}
  (saved : Loaded R s p h P)
  (b₀ : (adjustedLedger z k (coords d) r₀.seq v.cols r₀.tint r₀.price label).Valid
      (Recover.restore z.split q z.boss P k) (R.hub k) p s)

def direct (X : ∀ i, Fin (d i).n → Fin N → F) (v : Revision r₀) :=
  Wedge.extend (F:=F) (live d X) ∘ v.cols
def grow (X : ∀ i, Fin (d i).n → Fin N → F) (v : Revision r₀)
    (i : Fin r₀.seq.length) := trim z k (r₀.price i) (direct X v i)
def correction (X : ∀ i, Fin (d i).n → Fin N → F) (v : Revision r₀)
    (i : Fin r₀.seq.length) := adjustAt z k (r₀.price i) (direct X v i)

include showing in
theorem direct_zone (i : Fin r₀.seq.length) : direct X v i ∈ Area := by
  change (∑ j, v.cols i j • live d X j) ∈ Area
  exact sum_mem fun j _ => (zone F (grove R k)).smul_mem _ (at_parent showing j)

include showing in
theorem direct_grade (i : Fin r₀.seq.length) :
    Below P₀ (r₀.price i) (direct X v i) (Wedge.extend (coords d) (v.cols i)) :=
  Below.linear (layered showing) (v.fee i)

include showing b₀ saved in
theorem shows_grow :
    Shows R p s k (adjustedLedger z k (coords d) r₀.seq v.cols r₀.tint r₀.price label) (grow X v) := by
  refine ⟨fun i => trim_zone z (direct_zone showing i),?_,?_⟩
  · intro j
    exact trim_shade z (direct_zone showing j) (lift_solid (vivid showing) (v.hue j))
      (direct_grade showing j)
  intro j
  exact trim_above z saved (direct_zone showing j) (direct_grade showing j) (b₀.pack.free (some j))

include showing in
theorem interval (i : Fin r₀.seq.length) (m : correction X v i ≠ 0) :
    P₀ (R.hub k) ≤ r₀.price i ∧ r₀.price i ≤ p (R.hub k) + (h (R.hub k)).1 :=
  pivot_paid z (direct_grade showing i) m

theorem compute (φ : Dual F V) (i : Fin r₀.seq.length) :
    φ ((E.comp (back z)) (grow X v i)) =
      (φ ∘ E ∘ live d X) ⬝ᵥ v.cols i - correction X v i * φ (E (axis F (R.hub k))) := by
  rw [LinearMap.comp_apply,grow,trim_exact,map_sub,map_smul,map_sub,map_smul,smul_eq_mul]
  congr 1
  simp only [direct,Wedge.extend,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,
    Function.comp_apply,dotProduct,smul_eq_mul,mul_comm]

theorem compute_correction (i : Fin r₀.seq.length) :
    correction X v i = if r₀.price i ≤ p (R.hub k) + (h (R.hub k)).1 then
      source d X ⬝ᵥ v.cols i else 0 := by
  rw [correction,adjustAt,source,← Atlas.read (live d X) (raw z k),pair]
  rfl

end Shadow
end NR15.Flag.Ordered
