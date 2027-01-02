import NR15.Blank.Tape

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Blank


open NR53 NR53.Branched NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open Finset Matrix Skew
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o j t u k m : ℕ}
  {θ ρ φ : Fin n → Fin n} {π χ τ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {c d a b : Upper (Fin n)} {α : Spin.Structure (Fin n)} {l : ℤ}
  {I : Finset ℕ} {ζ : Fin n} {x : Gauge} {w : Set (Fin n) → Prop}

open NR53.Repair.Actual NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR15.Flag.Lobby
variable [NeZero n] {μ : Replace.Packet F} {δ : Fin n → Bool}
  {N H A B : ℕ}

open NR15.Root NR15.Root.Slice NR15.Root.Weave

theorem covered (up : Upward w) (sep : c.Separate)
    (u : Deep w c) (e : c.Site l α) (p : ζ ∈ α.zone) :
    spent (fun _ => True) ζ c = spent w ζ c := by
  induction c with
  | real => exact False.elim e
  | cut => rfl
  | merge c d f g =>
    rw [spent,spent]
    rcases e with h|h
    · have j := Set.disjoint_left.mp sep.2.2 (c.hidden_subset (h.below p))
      rw [f sep.1 (fun _ _ a => u (Or.inl a)) h,spent_out j,spent_out (w:=w) j]
    have j := Set.disjoint_left.mp sep.2.2.symm (d.hidden_subset (h.below p))
    rw [g sep.2.1 (fun _ _ a => u (Or.inr a)) h,spent_out j,spent_out (w:=w) j]
  | rise t c ih =>
    have h : w c.zone := up (e.below.trans c.hidden_subset) (u e)
    rw [spent,spent,ih sep u e]
    simp only [h,and_true]

structure Ok (μ : Replace.Packet F) (δ : Fin n → Bool) (c : Upper (Fin n)) : Prop where
  base : Ripe c
  size : μ.1 = c.nodes
  sound : ∃ θ π τ χ Q A₀, Upper.Kept (orderTag n μ).Known true 0 c θ π τ χ Q A₀ ∧
    ∀ i, χ i % 2 = 1
  dark : ∀ k < μ.1, ∃ i ∈ Old.area n μ k, δ i = true

theorem fresh_margin (z : Choice w x o c d I) (h : Ok μ δ c)
    (dark : ∀ l α, c.Site l α → α.zone.Nonempty) :
    Margin c μ x.1 := by
  obtain ⟨θ,π,τ,χ,Q,A₀,q,odd⟩ := h.sound
  intro l α e
  obtain ⟨i,p⟩ := dark _ _ e
  exact ⟨i,p,by rw [total h.base q odd h.size]; exact high z e p⟩

theorem fresh_low (z : Choice w x o c d I) (h : Ok μ δ c)
    (s : x.2 = 1) (up : Upward w) (sep : c.Separate)
    (a : ∀ L, big (Slice.sort N H A) δ L → w L) :
    Low N H (A+1) c μ δ x.1 := by
  obtain ⟨θ,π,τ,χ,Q,A₀,q,odd⟩ := h.sound
  intro i
  apply le_trans _ (spent_le (ζ:=i) z up sep s)
  split
  · rename_i e
    obtain ⟨_,_,p,g⟩ := source e
    rw [total h.base q odd h.size,covered up sep z.space.2 p g]
  rw [←recorded (δ:=δ) w h.base q odd h.size]
  unfold amount
  apply sum_le_sum
  intro k y
  split
  · rename_i p
    obtain ⟨j,u|u⟩ := p
    · rw [ite_eq_left (show i ∈ Old.area n μ k ∧ w (Old.area n μ k) from
        ⟨j,a _ ⟨smaller u,h.dark k (mem_range.mp y)⟩⟩)]
    exact (u (by simp)).elim
  exact Nat.zero_le _


end NR15.Blank
