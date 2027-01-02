import NR15.Root.MdSwapEq
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pivot
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut

open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
open NR15.Root.Needles
variable {z : Lens F}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank

variable {X Y : Grid F} {j₀ : ℕ} {M : ℕ}

open NR15.Root.Tidy
variable {b₀ m₀ : Mem Bool} {L : Hull.Layers}
local notation "pick₀" => unmarked n κ μ b₀ N H a
local notation "χ₀" => fun i : Fin n => b₀ i.val

local notation "U₀" => chain (Reel.step n κ) (pick₀) (Prod.fst κ)
variable {pick : ℕ → Prop}

open NR15.Contact NR15.Root.Thin
variable {C R : Matrix (Fin n) (Fin n) F}
variable {w : Set (Fin n) → Prop} {ν : Replace.Packet F} {c₀ : Mem Bool}

omit [NeZero n] in
theorem hidden (g : γ.internal i j) : i ∈ γ.hidden ∧ j ∈ γ.hidden := by
  induction γ with
  | real => exact g.elim
  | cut => exact g
  | merge _ _ u v =>
    rcases g with a|a
    · exact ⟨.inl (u a).1,.inl (u a).2⟩
    exact ⟨.inr (v a).1,.inr (v a).2⟩
  | rise _ _ v => exact v g

theorem away (e : Upper.Kept (orderTag n κ).Known r₀ o γ ρ π P σ T E)
    (a : Deep w γ) (y₀ : Upward w) (ri : Ripe γ)
    (p : o ≤ k) (q : k < o+γ.nodes)
    (h : ¬ w (Old.area n κ k)) :
    Old.area n κ k ⊆ γ.hiddenᶜ := by
  induction e with
  | real =>
    rw [Upper.nodes,show _ = 0 from ri] at q
    omega
  | cut =>
    rw [Upper.nodes] at q
    omega
  | @merge o α β _ π p' σ _ _ _ _ b c d f g =>
    rw [Upper.nodes,← Nat.add_assoc] at q
    rcases lt_or_ge k (o+α.nodes) with v|v
    · have t := f (fun _ _ s => a (.inl s)) ri.1 p v
      intro i y u
      exact Or.elim u (t y) (fun j => Set.disjoint_left.mp d
        (b.taped.span.inside _ p v i y) (β.hidden_subset j))
    have t := g (fun _ _ s => a (.inr s)) ri.2 v q
    intro i y u
    exact Or.elim u (fun j => Set.disjoint_right.mp d
      (c.taped.span.inside _ v q i y) (α.hidden_subset j)) (t y)
  | @raise o γ ρ π P σ T E b j v pin A e u f y g z c t r v₀ entry ih =>
    rw [Upper.nodes,← Nat.add_assoc] at q
    rcases (Nat.le_of_lt_succ q).eq_or_lt with rfl|v
    · intro i t w
      have p₀ : i ∈ γ.hidden := w
      have m : ∃ l β, γ.Site l β ∧ i ∈ β.zone := by
        clear * - p₀
        induction γ with
        | real => exact p₀.elim
        | cut l β => exact ⟨l,β,⟨rfl,rfl⟩,p₀⟩
        | merge γ δ u v =>
          rcases p₀ with p|p
          · obtain ⟨l,β,d,f⟩ := u p
            exact ⟨l,β,.inl d,f⟩
          obtain ⟨l,β,d,f⟩ := v p
          exact ⟨l,β,.inr d,f⟩
        | rise _ _ u => exact u p₀
      obtain ⟨l,β,d,f⟩ := m
      exact h ((Old.known_area entry).symm ▸ a.out (by assumption) d)
    exact ih a ri p v
  | adjust _ _ _ ih => exact ih a ri p q

theorem protected_hidden (r : Raw n χ κ D p₀)
    (e : Upper.Kept (orderTag n κ).Known r₀ 0 γ ρ π P σ T E)
    (q : κ.1 = γ.nodes) (ri : Ripe γ) (d : Deep (big (sort N H a) (fun i => b₀ i.val)) γ) :
    Forest.Block γ.hiddenᶜ (U₀) ∧ Forest.Block γ.hiddenᶜ (U₀)⁻¹ := by
  apply supported r _ le_rfl
  intro t b h
  exact away e d (upward _ _) ri (Nat.zero_le _) (by omega) h.1

omit [NeZero n] in
theorem big_same {L : Set (Fin n)} {χ' : Fin n → Bool} (r : Size)
    (u : ∀ i ∈ L, χ i = χ' i) : big r χ L ↔ big r χ' L := by
  have e : Cut.mass r χ L = Cut.mass r χ' L := by
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ L
    · rw [u i h]
    simp [h]
  rw [big,big,e]
  exact and_congr_right' (exists_congr (fun i => and_congr_right (fun h => by rw [u i h])))

structure Same (n : ℕ) (κ ν : Replace.Packet F) (μ : Fin n → Prop) (b c : Mem Bool) : Prop where
  count : κ.1 = ν.1
  zone : ∀ k < κ.1, Old.area n κ k = Old.area n ν k
  pin : ∀ k < κ.1, ¬Reel.flagged κ μ k → (κ.2.1.2 k).1 = (ν.2.1.2 k).1
  col : ∀ k < κ.1, ¬Reel.flagged κ μ k → ∀ i : Fin n, κ.2.2 k i.val = ν.2.2 k i.val
  bits : ∀ i : Fin n, ¬μ i → b i.val = c i.val

namespace Same
variable (e : Same n κ ν μ b₀ c₀)
include e

omit [NeZero n] in
theorem clean (s : k < κ.1) :
    pick₀ k ↔ unmarked n ν μ c₀ N H a k := by
  have y : Reel.flagged κ μ k ↔ Reel.flagged ν μ k := by
    rw [Reel.flagged,Reel.flagged,e.zone k s]
  by_cases h : Reel.flagged κ μ k
  · simp [unmarked,h,y.mp h]
  rw [unmarked,unmarked,← y,Slice.heavy,Slice.heavy,← e.zone k s,
    big_same (χ':=fun i => c₀ i.val) _ (fun i u => e.bits i (fun g => h ⟨i,u,g⟩))]

theorem step (s : k < κ.1) (h : ¬Reel.flagged κ μ k) :
    Reel.step n κ k = Reel.step n ν k := by
  have g : (orderTag n κ).col k = (orderTag n ν).col k := by
    funext i
    exact (rectangle_in κ.2.2 s i.isLt).trans ((e.col k s h i).trans
      (rectangle_in ν.2.2 (s.trans_eq e.count) i.isLt).symm)
  have p : Old.pin n κ k = Old.pin n ν k := by rw [Old.pin,Old.pin,e.pin _ s h]
  rw [Reel.step,Reel.step,Old.delta,Old.delta,g,p]

theorem agree (s : k ≤ κ.1) :
    chain (Reel.step n κ) (pick₀) k =
      chain (Reel.step n ν) (unmarked n ν μ c₀ N H a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have u := ih (Nat.le_of_succ_le s)
    by_cases h : pick₀ k
    · rw [taken h,taken ((e.clean s).mp h),e.step s h.2,u]
    rw [skipped h,skipped (mt (e.clean s).mpr h),u]

theorem whole :
    (U₀) = chain (Reel.step n ν) (unmarked n ν μ c₀ N H a) ν.1 := by
  rw [← e.count]
  exact e.agree le_rfl

theorem table : Tidy.backed κ b₀ N H a μ K = Tidy.backed ν c₀ N H a μ K := by
  rw [Tidy.backed,Tidy.backed,Slice.through,Slice.through,e.whole]

end Same

end NR15.Root.Pivot
