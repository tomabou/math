import NR15.Flag.Mixed
import NR15.Flag.OrderedCrownValue

/-! Filtering prices on an exposed mixed surface commutes with
the physical coefficient change. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Mixed
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs NR15.Root.Tags NR15.Tier.Tree
open NR15.Root NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {p n : ℕ}
  {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {f : Fin n → Prop} {z : Depot F} [DecidableEq H] [Fintype (Pillar R f)]


variable {d : Pillar R f → Ledger F n (Fin p)} {B : Pillar R f → Prop}
  {θ : ∀ j, Fin (d j).n → Fin n} {v : Fin n → Fin n → F} {w : Display F}
  {Q : H → Tagged F (Fin n) (Fin p)}
  (h₀ : Row.Valid d Q z) (u : Stored d B z θ v w)

include h₀ u

theorem Stored.solid (i : Fin n) :
    solid (evalAt n z.1.1.2) (price w i.val) (v i) := by
  by_cases r : Raw B i
  · intro j h
    rw [(u.raw i r).1] at h
    have t : j = i := by_contradiction fun e => h (by simp [axis,e])
    rw [t,(u.raw i r).2.2]; rfl
  unfold Raw at r
  push Not at r
  obtain ⟨k,b,e,g⟩ := r
  obtain ⟨a,rfl⟩ := u.cover k b i e g
  rw [u.vector _ b,u.wage _ b]
  exact (h₀ k).prices a

theorem Stored.trim (i j : Fin n) :
    (matrixForm (trimmed D z.1.1.2).form).val (v i) (v j) =
    if price w i.val + price w j.val = 0 then
      Fold.edgeAt (Bands.Level.count (Branched.start z 0)) (row w) i.val j.val else 0 := by
  have l := u.solid h₀ i
  have r := u.solid h₀ j
  split
  next e =>
    rw [u.matrix _ _ e,← Hubs.columns (v i),← Hubs.columns (v j)]
    simp only [map_sum,LinearMap.sum_apply]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro a _
    by_cases t : v i a = 0
    · simp [t]
    by_cases g : v j b = 0
    · simp [g]
    have h : z.1.1.2 a.val + z.1.1.2 b.val = 0 :=
      (congrArg₂ (· + ·) (l a t) (r b g)).trans e
    simp [matrix_at,trim_at,h]
  next e =>
    by_contra c
    obtain ⟨b,m,g⟩ := TF.supports c
    rw [← LinearMap.flip_apply] at g
    obtain ⟨a,t,o⟩ := TF.supports g
    rw [LinearMap.flip_apply,matrix_at,trim_at] at o
    exact e ((congrArg₂ (· + ·) (l a t) (r b m)).symm.trans
      (by_contradiction fun h => o (ite_eq_right h)))

end NR15.Flag.Ordered.Mixed


