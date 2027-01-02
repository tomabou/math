import NR15.Tier.CvStorm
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


open Spin.Fold NR15.Tier.Track Finset
namespace Record
variable {a v : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
    {test : Set (Fin n) → (Fin n → ℤ) → ((Fin n → F) →ₗ[F] (Fin n → F)) → Prop}


open Cedar


open Branched.Reduce Branched.Reduce.Peel

open Lobby

open Release Spin.Deferred.Mixed NR53.Repair.Actual.Gauge
variable {μ : Fin n → Fin n}

theorem broad_le : charge gate i (broad xs) ≤ charge gate i xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [broad,List.filter_cons]
    split
    · rw [charge,charge]; exact Nat.add_le_add_right ih _
    rw [charge]
    exact ih.trans (Nat.le_add_right _ _)

theorem keep_span (e : ∀ a ∈ twos xs, i ∉ a.domain) :
    span i (broad xs) = span i xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have k := ih (fun b z => e _ (List.mem_filter.mpr
      ⟨List.mem_cons_of_mem _ (List.mem_filter.mp z).1,(List.mem_filter.mp z).2⟩))
    by_cases d : tiny a = true
    · have h := e a (List.mem_filter.mpr ⟨List.mem_cons_self,d⟩)
      simp [broad,d,span,h] at k ⊢
      exact k
    simp [broad,d,span] at k ⊢
    exact k

theorem passing (u : Trace n κ η) (st : Match.Straight n χ κ) :
    due n η gate i ≤ due n κ gate i := by
  obtain ⟨xs,h,v⟩ := u
  have l : present (fun _ _ _ => True) 0 xs := by
    clear h v
    induction xs with
    | nil => trivial
    | cons a xs ih => exact ⟨trivial,ih⟩
  have y := broad_le.trans (compressed (norm h.2 st) l gate i).2.2.2
  rw [read_charge v.2,read_charge h.2,← h.1,← v.1] at y
  exact y

theorem budget_hidden (r : Admissible root μ π s γ)
    (tape : Upper.Kept (orderTag n κ).Known false 0 γ root π p s P A₀)
    (length : κ.1 = γ.nodes) (odd : ∀ i, s i % 2 = 1) (fee : ∀ i, π i = fees i.val)
    (pos : ∀ k < κ.1, 0 < (κ.2.1.2 k).2.2.2.1)
    (pos' : ∀ k < (trim n κ fees).1.1, 0 < ((trim n κ fees).1.2.1.2 k).2.2.2.1)
    (hi : i ∈ γ.hidden) :
    Lobby.allowance κ i.val = Lobby.allowance (trim n κ fees).1 i.val := by
  obtain ⟨xs,k,_,u,Y,Q,v,h,pa⟩ := Mixed.forest tape odd
  have left := r.along h
  have path := Reduce.stack u (length.trans k.symm)
  have d := v.partners left.large left.swaps
  have f : Reduce.Peel.Gathers μ (Fold.fold xs) π (trim n κ fees) :=
    Reduce.Peel.gather path d (fun i => (fee i).symm)
  have t := (keep_span (i:=i) (xs:=Fold.fold xs) (fun a z b =>
    (v.external left.large a z).2 b (show i ∈ Y.hidden by rw [h.hidden];exact hi))).trans fold_span
  rw [span_at u pos,span_at f.1.2 pos',← f.1.1,k,← length] at t
  exact Int.ofNat_inj.mp t.symm
end Record
end Arc
end Pinnacle.Express
end NR53.Repair.Actual.Middle.Veil

