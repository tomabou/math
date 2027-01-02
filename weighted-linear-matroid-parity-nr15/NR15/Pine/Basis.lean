import NR15.Tier.NbSwap
import NR15.Laurel.Changed
import NR15.Regrade.Simulate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pine


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar NR15.Laurel
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}
  {S : Selection r} {τ : Reprice.Task (Ordinary.Name p S) n} {heads : Mem ℕ}


def plain (n : ℕ) (f : Replace.Packet F) (μ : Fin n → Prop) : Set ℕ :=
  {k | k < f.1 ∧ ¬ Reel.flagged f μ k}

def Proper (n : ℕ) (x : Tableau F) (κ : Replace.Packet F) (μ : Fin n → Prop) :=
  Cedar.Initial (proxy x κ) n (plain n κ μ)

def Verified (n : ℕ) (x : Tableau F) (κ : Replace.Packet F) :=
  ∃ (α : Spin.Structure (Fin n)) (q : Fin n → ℤ) (θ : Bool)
    (P : FamilyOut F (Fin n)) (A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)),
    κ.1 = α.nodes ∧ Kept (orderTag n κ).Known θ 0 α (leafValues n x) q (shades n x) P A

theorem rules (b : Verified n x κ) : ∀ k < κ.1, Law n (proxy x κ) k := by
  obtain ⟨_,_,_,_,_,m,e⟩ := b
  intro k d
  exact law (x:=proxy x κ) (k:=k) e.taped (by intro i w;omega) (fun _ _ => rfl) (Nat.zero_le _)
    (by rw [Nat.zero_add,← m]; exact d)

theorem rating (b : Replayed α q x κ A) : Vote.Rated (proxy x κ) n := by
  obtain ⟨_,e⟩ := b.kept
  have c : Crop.Slots (Function.Embedding.refl _) (orderTag n κ) (Refill.tag (proxy x κ) n) :=
    ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ h => h,
      fun _ _ _ => rfl⟩
  exact ranked (x:=proxy x κ) b.played c (fun i _ => ⟨i,rfl⟩) (fun _ _ => rfl)
    (fun _ _ h => h) (legal e b.size)

theorem equal (d₀ : k < κ.1) (d₁ : k < κ'.1) (h : Laurel.Same n (proxy x κ) (proxy y κ') k) :
    Reel.step n κ k = Reel.step n κ' k := by
  have p : (κ.2.1.2 k).1 = (κ'.2.1.2 k).1 := h.pin
  have g : Old.pin n κ k = Old.pin n κ' k := by rw [Old.pin,Old.pin,p]
  have q : (orderTag n κ).col k = (orderTag n κ').col k := by
    funext i
    change rectangle κ.1 n κ.2.2 k i.val = rectangle κ'.1 n κ'.2.2 k i.val
    rw [rectangle_in _ d₀ i.isLt,rectangle_in _ d₁ i.isLt]
    exact h.col i
  rw [Reel.step,Reel.step,Old.delta,Old.delta,g,q]


end NR15.Pine
