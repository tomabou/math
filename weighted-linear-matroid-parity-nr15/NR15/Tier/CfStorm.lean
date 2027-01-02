import NR15.Tier.BzStorm
import NR15.Flag.RRMove

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open Phys Phys.Reader Phys.Reader.Collect Branched Rescan.Period
open Actual.Forest NR15 NR15.Root NR15.Flag NR15.Flag.RT
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {κ κ' η : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
    {χ : Fin n → Bool} {p q s π π' : Fin n → ℤ} {r : Bool}
    {α β : Spin.Structure (Fin n)} {γ ζ : Upper (Fin n)}
    {P Q : FamilyOut F (Fin n)} {A₀ A₁ B₀ C₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {root : Fin n → Fin n} {X Y Δ : Set (Fin n)} {fees : Mem ℤ}
    {rel : Fin n → Fin n → Prop} {gate : Set (Fin n) → Prop}
    {K H₀ : Form F (Fin n → F)} {σ : Session F (Fin n)}
    {J : Matrix (Fin n) (Fin n) F}

open Actual.Middle.Veil.Prefixes
variable {τ : Fin n → ℤ} {ρ : Fin n → Fin n}


namespace Arc


theorem actual {chk : Check F (Fin n)} (w : Upper.Kept chk r o γ root τ p s P A₀)
    (d : Disjoint γ.zone γ.hidden) (uni : γ.uniform s) :
    Kept chk r o γ.full τ p s P A₀ ∧ γ.full.uniform s ∧ γ.full.nodes = γ.nodes := by
  induction w with
  | real h => exact ⟨h,uni,rfl⟩
  | cut _ h _ _ _ => exact False.elim (Set.disjoint_left.mp d h h)
  | @merge o c g _ _ _ _ _ _ _ _ _ _ e a b =>
    rw [Upper.uniform] at uni
    obtain ⟨x,y,z⟩ := a (d.mono Set.subset_union_left Set.subset_union_left) uni.1
    obtain ⟨x',y',z'⟩ := b (d.mono Set.subset_union_right Set.subset_union_right) uni.2
    rw [← z] at x'
    refine ⟨.merge x x' e,?_,?_⟩
    · exact ⟨y,y'⟩
    · simp only [Upper.full,Upper.nodes,Spin.Structure.nodes,z,z']
  | @raise o c _ _ _ _ _ _ l _ _ _ _ _ pos held allow legal off cross small ran all entry u =>
    obtain ⟨x,y,z⟩ := u d uni
    rw [← z] at entry
    exact ⟨.raise x pos held allow legal off cross small ran all entry,y,
      by simp only [Upper.full,Upper.nodes,Spin.Structure.nodes,z]⟩
  | adjust _ oldOdd e u =>
    obtain ⟨x,_,z⟩ := u d (Upper.uniform.congr uni (fun i h => (e i h).2.2.1.symm))
    refine ⟨.adjust x oldOdd (fun i h => ⟨(e i h).1,(e i h).2.1,(e i h).2.2.1⟩),?_,z⟩
    exact Spin.Structure.uniform.congr (u d (Upper.uniform.congr uni
      (fun i h => (e i h).2.2.1.symm))).2.1 (fun i h => (e i h).2.2.1)

namespace Scope
variable (u : Scope κ fees π K χ gate)
include u


set_option maxHeartbeats 2200000 in
theorem real (w : Kept (Restricted gate rel Δ (orderTag n κ).Known) r o α τ p s P A₀)
    (v : Start κ (job κ fees) π o α.zone τ)
    (fit : FitsInside α A₀ (physical K))
    (odd : ∀ i, s i % 2 = 1) (uni : α.uniform s)
    (x : o ≤ k) (y : k < o+α.nodes) (g : gate (Old.area n κ k)) :
    Heard (Retie.next n κ fees) π (physical K) rel Δ k := by
  induction w with
  | void | pair => rw [Spin.Structure.nodes] at y;omega
  | @merge o α β _ _ _ _ _ _ _ a b e h j =>
    obtain ⟨l,m⟩ := fit.join a.clean.built.confined b.clean.built.confined e
    rw [Spin.Structure.uniform] at uni
    rw [Spin.Structure.nodes,← Nat.add_assoc] at y
    rcases lt_or_ge k (o+α.nodes) with t|t
    · exact h (v.sub Set.subset_union_left) l odd uni.1 x t
    have old : Kept (orderTag n κ).Known _ _ _ _ _ _ _ _ :=
      refine_check a (fun _ _ _ _ _ _ _ _ _ h => h.1)
    have z := v.across (γ:=.real α) e (.real (ρ:=id) old) odd u.feed l
    exact j z m odd uni.2 t y
  | @raise o α _ _ _ _ _ l _ _ _ _ a pos held allow legal off cross small ran all entry ih =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at y
    rcases lt_or_ge k (o+α.nodes) with t|t
    · exact ih v (fit.down a.clean.built cross) odd uni x t
    have eq : k = o+α.nodes := by omega
    subst k
    have z : α.zone = Old.area n κ (o+α.nodes) := Set.ext (fun i => (entry.1.area i).symm)
    have m := u.all (.raise a pos held allow legal off cross small ran all entry) (z.symm ▸ g)
    exact u.local_slot m v fit odd uni (fun _ i _ j => ⟨i,j⟩) z
      (by rw [Spin.Structure.nodes,← Nat.add_assoc]) entry.1.valid x
  | adjust _ oo e ih =>
    exact ih (v.reset fun i h => (e i h).1) fit oo
      (Spin.Structure.uniform.congr uni (fun i h => (e i h).2.2.symm)) x y

end Scope
end Arc
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

