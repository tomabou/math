import NR15.Flag.OrderedContact
import NR15.Flag.OrderedLocal

/-! Each output is computed by evaluating its flattened linear
form twice: once on the actual incoming values and once on the
unmasked pivot reading. This is valid for every linear probe. -/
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
  (good : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)
  (odd : ∀ i, s i % 2 = 1)
  (forgetful : (fun i => forget (q i)) = z.parts)
  (clean : NoInside R D.B) (a : Remote B E z.hubs)

variable {r₀ : Report d} {label : Fin r₀.seq.length → Finset L}
    (b₀ : (recordLedger z k (coords d) r₀.seq r₀.tint r₀.price label).Valid
      (Recover.restore z.split q z.boss P k) (R.hub k) p s)

def unmasked (d : ↥(TF.Children z k) → Ledger F N L) := raw z k ∘ coords d

include good odd forgetful b₀ in
theorem output (E : (Fin N → F) →ₗ[F] V) (j : Fin r₀.seq.length) :
    (E.comp (back z)) ((recordLedger z k (coords d) r₀.seq r₀.tint r₀.price label).column j) =
      Wedge.extend (F:=F) (E ∘ coords d) (emitted r₀.seq j) -
        (unmasked d ⬝ᵥ emitted r₀.seq j) • E (axis F (R.hub k)) := by
  let y := Wedge.extend (F:=F) (coords d) (emitted r₀.seq j)
  have u : y ∈ Area := by
    rw [← atlas_range odd forgetful (boxes good) (atlas good odd forgetful)]
    exact ⟨_,rfl⟩
  have f : trial z k y = 0 := b₀.pack.free (some j)
  have e : E y = Wedge.extend (F:=F) (E ∘ coords d) (emitted r₀.seq j) := by
    simp only [y,Wedge.extend,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,Function.comp_def]
  have t : raw z k y = unmasked d ⬝ᵥ emitted r₀.seq j := by
    rw [unmasked,← Atlas.read (coords d) (raw z k),pair]
  change (E.comp (back z)) (z.L₀ y) = _
  rw [linear E z u f,e,t]

include good odd forgetful b₀ in
theorem emitted_value (φ : Dual F V) (j : Fin r₀.seq.length) :
    φ ((E.comp (back z)) ((recordLedger z k (coords d) r₀.seq r₀.tint r₀.price label).column j)) =
      (φ ∘ E ∘ coords d) ⬝ᵥ emitted r₀.seq j -
        (unmasked d ⬝ᵥ emitted r₀.seq j) * φ (E (axis F (R.hub k))) := by
  rw [output good odd forgetful b₀ E j,map_sub,map_smul,smul_eq_mul]
  congr 1
  simp only [Wedge.extend,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,
    Function.comp_apply,dotProduct,smul_eq_mul,mul_comm]

end Shadow
end NR15.Flag.Ordered
