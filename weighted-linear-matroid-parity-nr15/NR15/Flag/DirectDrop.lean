import NR15.Flag.OrderedWire
import NR15.Flag.OrderedRatedLeaf

/-! A probe that has dropped the outgoing stem passes through the
whole layer by the unmodified scalar circuit. This is the exact,
single-pass version of the shadow law. -/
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


namespace Direct
open TF NR15.Root.Flag
variable [Fintype L] [DecidableEq F]
    {d : ↥(TF.Children z k) → Ledger F N L}
    (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
    (odd : ∀ i, s i % 2 = 1)
    (forgetful : (fun i => forget (q i)) = z.parts)
    {φ : Dual F (Fin N → F)}
    (skip : φ (axis F (R.hub k)) = 0)
    {r : Report d}
    {label : Fin r.seq.length → Finset L}

include skip in
theorem drop {x : Fin N → F} (b : x ∈ zone F (grove R k)) (z : Layer R p s h P) :
    φ (z.L₀ x) = φ x := by
  rw [← Hubs.columns x,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  by_cases t : x i = 0
  · simp [t]
  have a : R.ofAxis i = k := zone_iff.mp b i t
  rw [map_smul,map_smul,map_smul,Peel.L₀,offset_axis,map_add,map_smul,Wedge.home,a,skip,
    smul_zero,add_zero]

include good odd forgetful skip in
theorem read (u : Cells d → F) :
    φ (z.L₀ (Wedge.extend (F:=F) (coords d) u)) = (φ ∘ coords d) ⬝ᵥ u := by
  have h : Wedge.extend (F:=F) (coords d) u ∈ zone F (grove R k) := by
    rw [← atlas_range odd forgetful (boxes good) (atlas good odd forgetful)]
    exact ⟨_,rfl⟩
  rw [drop skip h z]
  simp only [Wedge.extend,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,
    Function.comp_apply,dotProduct,smul_eq_mul,mul_comm]

include good odd forgetful skip in
theorem output (j : Fin r.seq.length) :
    φ ((recordLedger z k (coords d) r.seq r.tint r.price label).column j) =
      (φ ∘ coords d) ⬝ᵥ emitted r.seq j :=
  read good odd forgetful skip _

end Direct
end NR15.Flag.Ordered
