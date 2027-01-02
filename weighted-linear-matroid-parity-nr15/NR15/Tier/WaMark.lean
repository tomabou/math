import NR15.Tier.SwHeight
/-! A cut of exactly the common depth, closed under ordinary pairs.
We retain the crossing branch in the current tree, so the estimate
continues to hold when neither endpoint is a current pivot. -/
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



def Complete (root : Fin n → Fin n) (Z : Set (Fin n)) :=
  ∀ i j, root i = root j → (i ∈ Z ↔ j ∈ Z)

theorem shared_nonneg (κ : Replace.Packet F) (i j : Fin n) (o a : ℕ) :
    0 ≤ shared κ i j o a := by
  apply sum_nonneg
  intro u _
  unfold amountAt
  split <;> simp

theorem shared_mirror (κ : Replace.Packet F) (i j : Fin n) (o a : ℕ) :
    shared κ i j o a = shared κ j i o a := by
  simp only [shared,amountAt,and_comm]

theorem closed_zone (α : Spin.Structure (Fin n)) : Closed α.zone α :=
  fun _ _ t _ => (Spin.Structure.member t).2

theorem no_cross (h : Disjoint α.zone Y₀) : radius Y₀ α = 0 :=
  Closed.zero (fun _ _ u d => (Set.disjoint_left.mp h (Spin.Structure.member u).1 d).elim)

theorem whole_pairs (b : Binary root) (h : Built r α π p σ T A₀) (t : respects root α) :
    Complete root α.zone := fun _ _ u =>
  ⟨fun e => (Spin.Structure.member (closed_pair b h t e u)).2,
    fun e => (Spin.Structure.member (closed_pair b h t e u.symm)).2⟩

theorem shared_cut (b : Binary root)
    (h : Taped (orderTag n κ).Known r o α π p σ T A₀)
    (t : respects root α) (e : i ∈ α.zone) (q : root i ≠ root j) :
    ∃ Z ⊆ α.zone, i ∈ Z ∧ j ∉ Z ∧ Complete root Z ∧
      radius Z α ≤ 2*shared κ i j o α.nodes := by
  induction h with
  | void => exact e.elim
  | @pair a v w d l m y u z =>
    let γ : Spin.Structure (Fin n) := .pair w v
    have r : j ∉ γ.zone := by
      intro g
      rcases e with rfl|rfl <;> rcases g with rfl|rfl
      · exact q rfl
      · exact q t
      · exact q (Eq.symm t)
      · exact q rfl
    exact ⟨γ.zone,Set.Subset.rfl,e,r,whole_pairs (F:=F) (r:=false) b (Built.pair y u z) t,
      (closed_zone γ).zero.le.trans (mul_nonneg (by decide) (shared_nonneg _ _ _ _ _))⟩
  | @merge o α β π p σ T U A B a c d l k =>
    rw [Structure.nodes,shared_join]
    rcases e with u|u
    · obtain ⟨Z,z,g,m,v,r⟩ := l t.1 u
      refine ⟨Z,z.trans Set.subset_union_left,g,m,v,?_⟩
      rw [radius,no_cross (d.symm.mono_right z),shared_none c (Set.disjoint_left.mp d u),add_zero]
      exact max_le r (mul_nonneg (by decide) (shared_nonneg _ _ _ _ _))
    obtain ⟨Z,z,g,m,v,r⟩ := k t.2 u
    refine ⟨Z,z.trans Set.subset_union_right,g,m,v,?_⟩
    rw [radius,no_cross (d.mono_right z),shared_none a (Set.disjoint_left.mp d.symm u),zero_add]
    exact max_le (mul_nonneg (by decide) (shared_nonneg _ _ _ _ _)) r
  | @raise o α π p σ T A l a v h H child pos held al legal off small low all entry u =>
    change i ∈ α.zone at e
    by_cases s : j ∈ α.zone
    · obtain ⟨Z,z,g,m,w,r⟩ := u t e
      refine ⟨Z,z,g,m,w,?_⟩
      have d : Divides Z α.zone := fun q => q.elim (fun f => m (f s)) (fun f => Set.disjoint_left.mp f e g)
      have y : (κ.2.1.2 (o+α.nodes)).2.2.2.1 = l := entry.time
      rw [Structure.nodes,radius,ite_eq_left d,shared,sum_range_succ,← shared,amountAt,
        known_area (κ:=κ) entry,y,ite_eq_left (And.intro e s),Int.toNat_of_nonneg pos.le]
      omega
    refine ⟨α.zone,Set.Subset.rfl,e,s,whole_pairs b child.built t,?_⟩
    exact (closed_zone (.stretchBy l α)).zero.le.trans
      (mul_nonneg (by decide) (shared_nonneg _ _ _ _ _))
  | adjust _ _ _ f => exact f t e

end NR15.Radius
