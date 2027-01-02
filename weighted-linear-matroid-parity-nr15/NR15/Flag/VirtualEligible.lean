import NR15.Flag.VirtualMirror
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
open NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {π π₁ τ p : Fin n → ℤ} {ρ θ : Fin n → Fin n} {χ : Fin n → Bool}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F} {f : Mem ℕ} {I : Finset ℕ}
  {m lit : Mem Bool} {i j : Fin n} {Z : Set (Fin n)} {z : Lens F} {r : Size}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}


open NR15.Cedar NR15.Vote NR15.Root.Labels NR15.Laurel NR53.Branched.UpperFile

def Enough (n : ℕ) (κ : Replace.Packet F) (π : Fin n → ℤ) (m : Mem Bool) (Z : Set (Fin n)) :=
  ∀ k < κ.1, m k = true → Disjoint Z (Old.area n κ k) → Wins (replica n π κ) n k

section
open Lens
variable [NeZero n] {Y : Set (Fin n)}
    (v : Lens.Ready z r c d I θ π₁ τ Q A) (u : Overlay n μ z.tape π π₁ f I)
    (ballot : Weave.Rated n μ Y π) (q : ∀ k < μ.1, Old.pin n μ k ∈ Old.area n μ k)
include v u ballot q

theorem cold_enough : Enough n z.tape π₁ (z.rest r) ∅ := by
  intro k h t _
  by_cases p : Extra f μ.1 k
  · exact u.self_wins h p
  obtain ⟨j,x,rfl⟩ := Overlay.origin p
  apply u.original_wins ballot q x
  intro l y e
  exact distinct_cold v u l y e (held v u y e) _ h t (e j x)

theorem hot_enough : Enough n z.tape π₁ (z.kept r) c.hidden := by
  intro k h t y
  have p : ¬Extra f μ.1 k := fun e => distinct_hot v u k h e t
  obtain ⟨j,x,rfl⟩ := Overlay.origin p
  apply u.original_wins ballot q x
  intro l b e
  obtain ⟨_,w⟩ := v.freeze.canonical.lock v.tape v.odd
  exact y.symm.mono_right (v.off w _ b (held v u b e))

end

namespace Eligible
variable [NeZero n] {γ : Upper (Fin n)} {κ : Replace.Packet F} {s : Fin n → ℤ}
  {y : Refill.File F} {P : FamilyOut F (Fin n)}

theorem kept_win
    (v : Upper.Kept (orderTag n ν).Known true 0 γ ρ p s (signs χ) P A)
    (e : ν.1 = γ.nodes)
    (q : ∀ k < κ.1, Old.pin n κ k ∈ Old.area n κ k)
    (con : NR15.Root.Labels.Coherent n κ π m Z p)
    (u : Enough n κ π m Z)
    (t : ν = clip n κ m)
    (b : y.tape = ν) (f : ∀ i ∈ γ.zone, y.table.2 i.val = p i)
    (d : k < ν.1) (empty : Disjoint Z (Old.area n ν k)) : Wins y n k := by
  subst ν
  let x := replica n π κ
  obtain ⟨r,w,a⟩ := listed m (show k < idx m κ.1 from d)
  let l := pos m κ.1 k
  have h : Old.area n (clip n κ m) k = Old.area n κ l := Tidy.zone d
  rw [h] at empty
  obtain ⟨f₀,d₀⟩ := con _ r w empty
  have q₀ : Old.area n κ l ⊆ γ.zone := by
    rw [← h]
    exact fun _ a => v.taped.span.inside _ (Nat.zero_le _) (by rw [zero_add,← e];exact d) _ a
  have oh : Wins x n l := u l r w empty
  rw [← a]
  exact cropped_win (x:=x) rfl b r w (fun i t =>
    (valid_replica π κ i).trans ((f₀ i t).trans (f i (q₀ t)).symm))
    d₀ (q _ r) oh



theorem initial_for
    (v : Upper.Kept (orderTag n ν).Known true 0 γ ρ p s (signs χ) P A)
    (e : ν.1 = γ.nodes)
    (q : ∀ k < κ.1, Old.pin n κ k ∈ Old.area n κ k)
    (con : NR15.Root.Labels.Coherent n κ π m Z p) (u : Enough n κ π m Z)
    (t : ν = clip n κ m)
    (b : y.tape = ν) (f : ∀ i ∈ γ.zone, y.table.2 i.val = p i) :
    Initial y n (clean n y Z) := by
  have y₀ : Upper.Kept (Refill.tag y n).Known true 0 γ ρ p s (signs χ) P A := by
    rw [← b] at v;exact v
  have num : y.count = γ.nodes := by change y.tape.1 = _;rw [b,e]
  refine ⟨fun _ h => h.1,?_,?_⟩
  · intro k h l z i d e
    refine ⟨z.trans h.1,fun j m => h.2 j ?_⟩
    exact (y₀.taped.span.nested l k (Nat.zero_le _) z.le
      (by rw [Nat.zero_add,← num];exact h.1)).resolve_right (fun y => y i e d) j m
  intro k h
  refine ⟨kept_win v e q con u t b f (by rw [e,← num];exact h.1) ?_,?_⟩
  · rw [← b]
    exact Set.disjoint_right.mpr h.2
  exact narrow y₀.taped (by intro i w;omega) (fun i w => (f i w).symm) rfl
    (Nat.zero_le _) (by rw [Nat.zero_add,← num];exact h.1)

theorem inherited_for
    (v : Upper.Kept (orderTag n ν).Known true 0 γ ρ p s (signs χ) P A)
    (e : ν.1 = γ.nodes)
    (q : ∀ k < κ.1, Old.pin n κ k ∈ Old.area n κ k)
    (con : NR15.Root.Labels.Coherent n κ π m ∅ p) (u : Enough n κ π m ∅)
    (t : ν = clip n κ m) :
    Weave.Rated n ν γ.zone p := by
  intro y b f
  have num : y.count = ν.1 := by change y.tape.1 = _;rw [b]
  apply rank_of_wins
  · intro k h
    exact kept_win v e q con u t b f (h.trans_eq num) (Set.empty_disjoint _)
  intro k h
  exact ⟨_,Weave.names v e b k h⟩


end Eligible

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry

