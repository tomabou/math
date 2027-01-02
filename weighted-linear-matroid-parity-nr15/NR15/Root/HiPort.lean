import NR15.Root.HiRelay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR53.Branched.Rescan.Period NR53.Phys.Reader NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {n m r p r' p' : ℕ}
  {S : Selection r} {T : Selection r'} {a : Layout p S n} {a' : Layout p' T m}
  {C G : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin m) (Fin m) F}
  {z₀ z₁ : Depot F} {x₀ x₁ : Tableau F} {v₀ v₁ : Addr} {mp : Courier.Mix F}
  {Z : Set (Fin n)}
open NR53.Phys.Bands

structure Binds (a : Layout p S n) (a' : Layout p' T m)
    (C : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin m) (Fin m) F)
    (z₀ z₁ : Depot F) (mp : Courier.Mix F) (Z : Set (Fin n)) (σ : Fin n → Fin m)
    (L : (Fin n → F) →ₗ[F] (Fin m → F)) : Prop where
  retained : Retained (Branched.start z₀ 0) (Branched.start z₁ 0) (log n) σ Z
  number : ∀ i : Fin p, ∀ b, ∃ j : Fin p', j.val = i.val ∧ σ (a.leg (i,b)) = a'.leg (j,b)
  unit : ∀ i, survives (Branched.start z₀ 0) (log n) i → L (axis F i) = axis F (σ i)
  table : ∀ Y π, Stored C z₀.1.1.1.1.2 Y π → Supported π Y (Set.range a.leg \ Z) →
    Updated B z₁.1.1.1.1.2 L Y π (Courier.amend n z₀.1.1.1.1.2 mp z₁.1.1.1.2.2.2 π)

theorem binds [NeZero n] (m₀ : Names a v₀) (m₁ : Names a' v₁)
    (e : ∀ i, i ∉ Z) (u : z₁.1.1.1.1.1 = m) (w : p' = p)
    (h : Relay n p z₀ z₁ x₀ x₁ v₀ v₁ mp G)
    (k : readable n x₀ = C) (k' : readable m x₁ = B) :
    ∃ σ L, Binds a a' C B z₀ z₁ mp Z σ L := by
  have l := u.symm.trans h.size
  clear u
  subst m p'
  subst C B
  refine ⟨id,Courier.change G,h.retained Z e,?_,fun i v => Courier.fixes h.status.unit (h.map i v),?_⟩
  · intro i b
    exact ⟨i,rfl,Fin.ext ((signal_id m₀ i b).symm.trans ((h.number i.val i.isLt b).trans (signal_id m₁ i b)))⟩
  intro Y π y k
  rw [h.raw,h.rows]
  apply h.status.delivers y
  rw [real_id m₀]
  exact fun i u j v => (k i u j v).1

end Logbook
end NR15.Root.High
