import NR15.Tier.Meld
import NR15.Tier.Emits

/-! Absence of a neutral choice passes down the actual history.
At each local equality problem the whole nonempty vacuum vanishes. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags
variable {F I L H : Type} [Field F] [DecidableEq L]

def Safe (Q : H → Tagged F I L) (T : Set H) :=
  ∀ k ∈ T, ∀ J, J ≠ ∅ → ∀ y, Value Q k J y → vac y = 0

variable {n : ℕ} {p s : Fin n → ℤ} {h : Fin n → Pile F}
  {U : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {T : Set H}
  {J : Finset L} {w b : ℤ} {x y : Channel F (Fin n)}
  (z : Layer R p s h P)

theorem vacuum (k : H) (y : Channel F (Fin n)) :
    vac (meld z k y) = vac ((contact z).C y) := by
  simp only [meld,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    focus_def,basisElt,map_add,map_smul,map_one,map_mul,vac_gen,zero_mul,add_zero,
    smul_eq_mul,mul_one,vac_push]

theorem intra {j : z.Tops} (u : OnAxes {a | z.hubs.ofAxis a = j} y) :
    (contact z).C y = y := by
  apply Front.no_contact u
  intro i hi k hk
  have e : R.ofAxis i = R.ofAxis k :=
    (z.belongs i).symm.trans ((congrArg z.boss (Eq.trans hi (Eq.symm hk))).trans (z.belongs k))
  have a : z.pin i = z.pin k := congrArg Subtype.val (Eq.trans hi (Eq.symm hk))
  have v : z.K i k = 0 := by
    rw [Peel.K,of_apply,ite_eq_left e]
    rw [Peel.pin,Peel.pin,← e] at a
    exact (z.valid _).inside.distinct _ rfl _ e.symm a
  rw [contact,exactForm,matrix_at,tightMatrix,of_apply,matrix_at,v,ite_self]

variable {z} {q : z.Tops → Tagged F (Fin n) L} {k : H}
  (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
  (forgetful : (fun i => forget (q i)) = z.parts)
  (safe : Safe (Recover.restore z.split q z.boss P) T)

include saved odd forgetful safe

theorem no_vacuum (m : k ∈ T) (ne : J ≠ ∅)
    (u : parts q z.boss k J w b x y) : vac ((contact z).C y) = 0 := by
  rw [← vacuum z k]
  exact safe k m _ ne _ (realized_meld saved odd forgetful u)

theorem safe_lower : Safe q (z.boss ⁻¹' T) := by
  intro j m J ne y v
  obtain ⟨a,b,x,t⟩ := v
  have u : parts q z.boss (z.boss j) J a b x y := by
    have r := Use.take (S := {k | z.boss k = z.boss j}) (k := j) rfl t (.empty _)
    simpa only [union_empty,add_zero,mul_one] using! r
  have e : OnAxes {i | z.hubs.ofAxis i = j} y := by
    refine OnAxes.in_span (V := stars F (z.hubs.hub j) _) ?_ (fun _ => on_star (z.hubs.own j))
    rw [← (realizes (z.loaded.shape odd) j).span]
    exact Submodule.subset_span ⟨a,b,x,Real forgetful t⟩
  rw [← intra z e]
  exact no_vacuum saved odd forgetful safe m ne u

end NR15.Tier.Tree
