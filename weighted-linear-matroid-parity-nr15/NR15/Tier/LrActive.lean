import NR15.Tier.LrCall
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair Matrix Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d u v N H Q : ℕ}
  {i j : Fin n} {Y : Type} {κ : Replace.Packet F} {m : Mem Bool} {μ : Fin n → Prop}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ} {α : ι → Y}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool} {y : ι → Schedule}
  {n₀ d₀ a₀ b₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {m₀ : ι → Bool}
  {w : ι → Mem ℤ} {X : ι → Grid F} {s : ι → Ids}


abbrev Packet (F : Type) :=
  ((Replace.Packet F × Schedule) × Mem ℤ) × (ℕ × ℕ) × ℕ × Bool

def wrap (κ : Replace.Packet F) (y : Schedule) (w : Mem ℤ)
    (H a b : ℕ) (e : Bool) : Packet F :=
  (((κ,y),w),(H,a),b,e)

def task (κ : Replace.Packet F) (y : Schedule) (w : Mem ℤ)
    (H a b : ℕ) (e : Bool) (q t : ℕ) (X : Grid F) : Batch F :=
  ((((κ,w),selected κ y q t),(H,a),b,t),e,X)

def Prepared (n a b N H Q : ℕ) (κ : Replace.Packet F) (y : Schedule) :=
  ∃ (_inst : NeZero n) (d : ℕ) (μ : Fin n → Prop) (m : Mem Bool),
    Engine n d N H Q κ μ m ∧ Labels n κ μ y ∧ Profile n d a b

namespace Prepared
variable {u₁ : Schedule} (p : Prepared n a b N H Q κ u₁)
include p

theorem room {q t : ℕ} {e : Bool} {Z : Grid F}
    (d₀ : 0 ≤ δ) (a₁ : 0 < a)
    (h₁ : hits (task κ u₁ (times κ u₁) H a b e q t Z)) :
    Room δ (task κ u₁ (times κ u₁) H a b e q t Z) N (debt n κ u₁ q t)
      (adjust δ H (unitFee n a b N H κ u₁ q t)) := by
  obtain ⟨i,d,μ,m,h,z,j⟩ := p
  letI : NeZero n := i
  have v : 0 < (selected κ u₁ q t).1 := of_decide_eq_true h₁
  have r := h.within z v
  have s := (z.length_eq (q:=q) (t:=t)).trans_le
    ((card_filter_le ..).trans_eq (card_range _))
  have b₁ := j.rows.trans h.cols
  have a₂ := Compact.built (cover κ a t) a
  rw [charge_eq v]
  refine ⟨?_,?_,h.certify (e:=e) (X:=Z) z j a₁ v⟩
  · exact (Nat.cast_le.mpr (stamp_le h.wide b₁ _ _ _ _ _)).trans (grow d₀ h.positive _)
  exact cheap h.wide (a₂.bound.trans b₁) (j.cols.trans h.cols) (s.trans h.count) r δ _

theorem charge {q t : ℕ} (d₀ : 0 ≤ δ) :
    1 ≤ adjust δ H (unitFee n a b N H κ u₁ q t) ∧
    (κ.1:ℝ) ≤ adjust δ H (unitFee n a b N H κ u₁ q t) := by
  obtain ⟨i,d,μ,m,h,z,j⟩ := p
  letI : NeZero n := i
  have r := h.wide
  have u : N ≤ unitFee n a b N H κ u₁ q t := by unfold unitFee;omega
  exact ⟨(Nat.one_le_cast.mpr (r.trans_le u)).trans (grow d₀ h.positive _),
    (Nat.cast_le.mpr (h.count.trans u)).trans (grow d₀ h.positive _)⟩

theorem bill {q : ℕ} (e : Bool) (δ : ℝ) :
    ∑ j ∈ range κ.1, adjust δ H (unitFee n a b N H κ u₁ q (Height.pos e κ.1 j)) ≤
      adjust δ H (sheet N H Q) := by
  obtain ⟨i,d,μ,m,h,z,j⟩ := p
  letI : NeZero n := i
  exact h.bill z j q e δ

end Prepared
end NR15.Spur

