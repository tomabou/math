import NR15.Root.MdSilentSplit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carve
open NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
variable {I : Type} {L : I → Set (Fin n)} {X : Set (Fin n)} {g : I}
   {χ : Fin n → Bool} {pick : ℕ → Prop} {b₀ : Mem Bool}
   {C P₀ X₀ : Matrix (Fin n) (Fin n) F}
   {E₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
   {c₀ d₀ : Upper (Fin n)} {ρ : Fin n → Fin n}
   {M M₀ : Form F (Fin n → F)}
local notation "zone" => Old.area n κ
local notation "point₀" => Old.pin n κ
local notation "full₀" => chain (Reel.step n κ) (fun _ => True) (Prod.fst κ)

open NR53.Repair.Actual.Retie NR53.Wedge.Spin.Deferred.Ledger
variable [Fintype I] [DecidableEq I]
   {B₀ : Base I n} {Ξ : I → Act F n}
   {trees : I → Upper (Fin n)} {start₀ : I → ℕ} {time : I → ℤ} {cards : I → Ticket F n}
   {o : ℕ} {sel : Finset I} {θ : Fin n → Fin n} {π₁ : Fin n → ℤ}
   {K₀ : Replace.Packet F}

open NR15.Root.Tidy NR53.Wedge.Spin.Deferred.Nested.Cut Cut.Lens
variable {warm cold : Mem Bool}
    {M₁ : ℕ} {D₁ : Postorder.Split.Table} {p₁ : Mem ℕ}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
local notation "little" => fun k => ¬ heavy n κ b₀ (sort N H a) k
local notation "cold₀" => clip n κ cold
local notation "warm₀" => clip n κ warm
local notation "χ₀" => fun i : Fin n => b₀ (Fin.val i)

def passing (n : ℕ) [NeZero n] (κ : Replace.Packet F) (b₀ : Mem Bool) (N H a : ℕ) :=
  chain (Reel.step n κ) (fun k => ¬ heavy n κ b₀ (sort N H a) k) κ.1

def restAt (n : ℕ) [NeZero n] (κ : Replace.Packet F) (b₀ : Mem Bool) (N H a : ℕ) :=
  chain (Reel.step n κ) (heavy n κ b₀ (sort N H a)) κ.1

theorem bound_eq (m : Mem Bool) (w : k < κ.1) (v : m k = true) :
    heavy n (clip n κ m) b₀ (sort N H a) (idx m k) ↔
    heavy n κ b₀ (sort N H a) k := by
  rw [heavy,zone_exact w v];rfl

theorem clipped (m : Mem Bool) (w : k ≤ κ.1) :
    chain (Reel.step n (clip n κ m))
        (fun k => ¬heavy n (clip n κ m) b₀ (sort N H a) k) (idx m k) =
      chain (Reel.step n κ) (fun k => m k = true ∧ ¬heavy n κ b₀ (sort N H a) k) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have q := ih (Nat.le_of_succ_le w)
    by_cases v : m k = true
    · rw [rank_yes _ _ v,Filtered.chain,Filtered.chain,q,step_eq w v,bound_eq m w v,and_iff_right v]
    rw [rank_no _ _ v,Filtered.skipped (h:=fun r => v r.1)]
    exact q

theorem restore_eq (r : Raw n χ κ D p₀) :
    (full₀) = passing n κ b₀ N H a * restAt n κ b₀ N H a :=
  (over_divides (y₀:=sort N H a)).split r le_rfl

theorem clearing (z : Raw n χ κ D p₀)
    (p : ∀ k < κ.1, cold k = true ↔ warm k ≠ true)
    (u : ∀ k < κ.1, Old.area n (cold₀) (idx cold k) ⊆ X ∨ cold k ≠ true)
    (v : ∀ k < (warm₀).1, ¬ heavy n (warm₀) b₀ (sort N H a) k →
      Old.area n (warm₀) k ⊆ Xᶜ) :
    passing n κ b₀ N H a =
      passing n (warm₀) b₀ N H a * passing n (cold₀) b₀ N H a := by
  have t : Stacks n κ (fun k => warm k = true ∧ ¬heavy n κ b₀ (sort N H a) k)
      (fun k => cold k = true ∧ ¬heavy n κ b₀ (sort N H a) k) (little) := by
    refine ⟨fun k h => by rw [p k h];tauto,?_⟩
    intro k h y j q w e
    have f := (u k h).resolve_right (fun r => r y.1)
    rw [zone_exact h y.1] at f
    have a := v _ (saved_at q w.1).1 (fun u => w.2 ((bound_eq _ q w.1).mp u))
    rw [zone_exact q w.1] at a
    exact a (e (z.proper h).pivot) (f (z.proper h).pivot)
  rw [passing,t.split z le_rfl]
  exact congrArg₂ (· * ·) (clipped warm (κ:=κ) le_rfl).symm
    (clipped cold (κ:=κ) le_rfl).symm

theorem bridge (d : Raw n χ K₀ D p₀)
    (oc : ∀ k < K₀.1, Old.area n K₀ k ⊆ X)
    (oa : Forest.Block Xᶜ A⁻¹)
    (cw : FixedOn L (passing n K₀ b₀ N H a)⁻¹)
    (ca : FixedOn L A⁻¹)
    (eq : between L K = Repair.transport
        (chain (Reel.step n K₀) (fun _ => True) K₀.1) C) :
    between L (Repair.transport (A * passing n K₀ b₀ N H a)⁻¹ K) =
      Repair.transport (restAt n K₀ b₀ N H a) (Repair.transport A⁻¹ C) := by
  have u : Forest.Block X (passing n K₀ b₀ N H a) :=
    (Thin.supported d (fun t h _ => oc t h) le_rfl).1
  have v : Forest.Block X (restAt n K₀ b₀ N H a) :=
    (Thin.supported d (fun t h _ => oc t h) le_rfl).1
  have k : IsUnit (passing n K₀ b₀ N H a) := d.charge _
  rw [Matrix.mul_inv_rev,(cw.mul ca).between_eq,eq,transport_comp,transport_comp,
    restore_eq d,← Matrix.mul_assoc,Matrix.mul_assoc _ A⁻¹,oa.comm u disjoint_compl_left,
    ← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp k),
    one_mul,oa.comm v disjoint_compl_left]

theorem first (z : Raw n χ κ D p₀)
    (d : Raw n χ (cold₀) D₁ p₁)
    (f : ∀ k < (cold₀).1, Old.area n (cold₀) k ⊆ X)
    (cw : FixedOn L (passing n (cold₀) b₀ N H a)⁻¹)
    (p : ∀ k < κ.1, cold k = true ↔ warm k ≠ true)
    (v : ∀ k < (warm₀).1, ¬ heavy n (warm₀) b₀ (sort N H a) k →
      Old.area n (warm₀) k ⊆ Xᶜ)
    (dc : ∀ g, L g ⊆ X)
    (eq : between L K = Repair.transport
        (chain (Reel.step n (cold₀)) (fun _ => True) (cold₀).1) C) :
    between L (lowTable κ b₀ N H a K) =
      Repair.transport (restAt n (cold₀) b₀ N H a) (lowTable (warm₀) b₀ N H a C) := by
  have cut := clearing z p (fun t h => or_iff_not_imp_right.mpr
    (fun a => f _ (saved_at h (not_not.mp a)).1)) v
  have va : Forest.Block Xᶜ (passing n (warm₀) b₀ N H a)⁻¹ := by
    unfold passing
    change Forest.Block Xᶜ (chain _ _ (idx warm κ.1))⁻¹
    rw [clipped _ le_rfl]
    refine (Thin.supported z (fun t h p => ?_) le_rfl).2
    have b := v _ (saved_at h p.1).1 (fun r => p.2 ((bound_eq _ h p.1).mp r))
    rwa [zone_exact h p.1] at b
  change between L (Repair.transport (passing n κ b₀ N H a)⁻¹ K) = _
  rw [cut]
  exact bridge d f va cw (.indep va (fun g => .inr (disjoint_compl_left.mono_right (dc g)))) eq


end NR15.Root.Carve
