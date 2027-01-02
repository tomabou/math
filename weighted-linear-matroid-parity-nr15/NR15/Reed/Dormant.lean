import NR15.Pine.Tile
import NR15.Tier.NbSwap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reed


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}


open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}
variable {a a' : Fin n → Fin n} {h h' : Fin n → Pile F}
open NR53.Repair NR53.Repair.Actual.Forest Matrix NR15.Pine
variable {i₀ : Fin n}


def active (f : Replace.Packet F) (μ : Fin n → Prop) (i : Fin n) (k : ℕ) :=
  i ∈ Old.area n f k ∧ Calm μ (Old.area n f k)

theorem calm : Calm μ (Old.area n f k) ↔ ¬ Reel.flagged f μ k :=
  ⟨fun m ⟨i,h,j⟩ => m i h j,fun h i e j => h ⟨i,e,j⟩⟩

theorem more (f : Replace.Packet F) (i : Fin n) (e : k ≤ l) :
    (code f i.val k).length ≤ (code f i.val l).length := by
  induction e with
  | refl => exact le_rfl
  | step _ ih =>
    rw [code]
    split
    · rw [List.length_cons];omega
    exact ih

theorem strict (e : k < l) (m : i ∈ Old.area n f k) :
    (code f i.val k).length < (code f i.val l).length := by
  apply Nat.lt_of_lt_of_le _ (more f i e)
  rw [at_head m,List.length_cons];exact Nat.lt_succ_self _

theorem outside (h : Reel.Orderly n f) (e : k < f.1)
    (m : ¬active f μ i k) (j : Fin n) :
    Reel.uncharged f μ (k+1) j i = Reel.uncharged f μ k j i := by
  unfold Reel.uncharged
  by_cases u : Reel.flagged f μ k
  · rw [Filtered.skipped (not_not.mpr u)]
  rw [Filtered.taken u]
  have q : i ∉ Old.area n f k := fun e => m ⟨e,calm.mpr u⟩
  conv => rhs; rw [← Matrix.mul_one (Filtered.chain _ _ k)]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) ((h.localAt k e).outer (.inr q))

theorem inert (h : Reel.Orderly n f) (d : k ≤ l) (e : l ≤ f.1)
    (m : ∀ o, k ≤ o → o < l → ¬ active f μ i o) (j : Fin n) :
    Reel.uncharged f μ l j i = Reel.uncharged f μ k j i := by
  induction d with
  | refl => rfl
  | @step l _ ih =>
    exact (outside h e (m _ (by omega) (Nat.lt_succ_self _)) j).trans
      (ih (by omega) (fun o a b => m o a (by omega)))

theorem paired_step (u : k < f.1) (v : l < g.1)
    (h : PairedRow n f g k l) (i : Fin n) (a : i ∈ Old.area n f k) (j : Fin n) :
    Reel.step n f k i j = Reel.step n g l i j := by
  obtain ⟨p,_,w⟩ := h.data ⟨i,a⟩
  have e : Old.pin n f k = Old.pin n g l := by rw [Old.pin,Old.pin,p]
  have c : (orderTag n f).col k i = (orderTag n g).col l i := by
    change rectangle f.1 n f.2.2 k i.val = rectangle g.1 n g.2.2 l i.val
    rw [rectangle_in _ u i.isLt,rectangle_in _ v i.isLt,w _ a]
  simp only [Reel.step,changeAt,Matrix.add_apply,Matrix.vecMulVec_apply,Old.delta,Wedge.offset,e,c]


end NR15.Reed
