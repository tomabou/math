import NR15.Tier.SwTake
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

def amountAt (κ : Replace.Packet F) (i j : Fin n) (m : ℕ) : ℤ :=
  if i ∈ area n κ m ∧ j ∈ area n κ m then ((κ.2.1.2 m).2.2.2.1.toNat:ℤ) else 0

def shared (κ : Replace.Packet F) (i j : Fin n) (o m : ℕ) :=
  ∑ l ∈ range m, amountAt κ i j (o+l)

theorem shared_join (κ : Replace.Packet F) (i j : Fin n) (o m k : ℕ) :
    shared κ i j o (m+k) = shared κ i j o m + shared κ i j (o+m) k := by
  simp only [shared,sum_range_add,Nat.add_assoc]

theorem shared_none (h : Taped (orderTag n κ).Known r o α π p σ T A₀)
    (m : i ∉ α.zone) (j : Fin n) : shared κ i j o α.nodes = 0 := by
  apply sum_eq_zero
  intro k t
  have e := mem_range.mp t
  exact ite_eq_right (fun u => m (h.span.inside (o+k) (by omega) (by omega) i u.1))

theorem shared_lower (h : Taped (orderTag n κ).Known r o α π p σ T A₀)
    (x : i ∈ Y₀) (y : j ∉ Y₀) : 2 * shared κ i j o α.nodes ≤ radius Y₀ α := by
  induction h with
  | void | pair => simp [radius,Structure.nodes,shared]
  | @merge o α β π p σ T U A B a b d l k =>
    rw [Structure.nodes,shared_join,radius]
    by_cases h : i ∈ α.zone
    · rw [shared_none b (Set.disjoint_left.mp d h),add_zero]
      exact l.trans (le_max_left _ _)
    rw [shared_none a h,zero_add]
    exact k.trans (le_max_right _ _)
  | @raise o α π p σ T A l a v h H child pos held al legal off small low all entry u =>
    have z : (κ.2.1.2 (o+α.nodes)).2.2.2.1 = l := entry.time
    rw [Structure.nodes,radius,shared,sum_range_succ,← shared,amountAt,
      known_area (κ:=κ) entry,z]
    by_cases q : Divides Y₀ α.zone
    · rw [ite_eq_left q,Int.toNat_of_nonneg pos.le]; split <;> omega
    · rw [ite_eq_right q]
      have e : ¬(i ∈ α.zone ∧ j ∈ α.zone) :=
        fun k => q (fun v => v.elim (fun v => y (v k.2)) (fun v => Set.disjoint_left.mp v k.1 x))
      rcases not_and_or.mp e with w|w
      · rw [shared_none child w,ite_eq_right e];simp
      have b : shared κ i j o α.nodes = shared κ j i o α.nodes := by
        simp only [shared,amountAt,and_comm]
      rw [b,shared_none child w,ite_eq_right e];simp
  | adjust _ _ _ t => exact t

end NR15.Radius
