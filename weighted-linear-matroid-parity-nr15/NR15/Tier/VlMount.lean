import NR15.Tier.VkMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}


theorem small_sub {U V : Set (Fin n)} (q : i ∈ U) (p : U ⊆ V) (x : Tiny V) :
    Tiny U := by
  obtain ⟨j,k,rfl⟩ := x
  by_cases c : j ∈ U
  · by_cases d : k ∈ U
    · exact ⟨j,k,Set.Subset.antisymm p (by simp [Set.insert_subset_iff,c,d])⟩
    exact ⟨j,j,Set.ext fun a => by
      have b := @p a
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,or_self] at *
      grind⟩
  have v : k ∈ U := by
    rcases Set.mem_insert_iff.mp (p q) with h|h
    · exact (c (h ▸ q)).elim
    exact (show i = k from h) ▸ q
  exact ⟨k,k,Set.ext fun a => by
    have b := @p a
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,or_self] at *
    grind⟩

theorem Safe.none_at (w : Safe n κ d₀) (b : Charted n κ χ y) (u : k < κ.1)
    (x : i ∈ Old.area n κ k) (m : 0 < d₀ i) : ¬ Tiny (Old.area n κ k) := by
  have g := b.fit u x
  obtain ⟨l,t,h,s⟩ := b.event (i:=i) (k:=1) (by decide)
    ((show 1 ≤ mountSlot κ i k from Nat.succ_pos _).trans g)
  have a : l ≤ k := by
    by_contra! r
    have := Charted.strict r x
    unfold mountSlot at *
    omega
  have e : Old.area n κ l ⊆ Old.area n κ k := by
    rcases a.eq_or_lt with rfl|r
    · exact Set.Subset.rfl
    exact (b.tape.ordered.monotone _ _ r u).resolve_right (fun z => Set.disjoint_left.mp z x h)
  exact fun d => w.wide l t ⟨i,h,s.ge.trans m⟩ (small_sub h e d)

theorem subdomain (h : a₀ ∈ Spin.Fold.fold xs) : ∃ c ∈ xs, c.domain = a₀.domain := by
  induction xs with
  | nil => simp [Spin.Fold.fold] at h
  | cons c xs ih =>
    have g (p : a₀ ∈ Spin.Fold.fold xs) : ∃ b ∈ c :: xs, b.domain = a₀.domain := by
      obtain ⟨a,b,t⟩ := ih p
      exact ⟨a,List.mem_cons_of_mem _ b,t⟩
    rw [Spin.Fold.fold] at h
    cases m : Spin.Fold.fold xs with
    | nil =>
      rw [m,Spin.Fold.insert,List.mem_singleton] at h
      exact ⟨c,List.mem_cons_self ..,by rw [h]⟩
    | cons d zs =>
      rw [m,Spin.Fold.insert] at h
      split at h
      · rename_i u
        rcases List.mem_cons.mp h with rfl|y
        · exact ⟨c,List.mem_cons_self ..,u.2⟩
        exact g (by rw [m];exact List.mem_cons_of_mem _ y)
      rcases List.mem_cons.mp h with rfl|y
      · exact ⟨_,List.mem_cons_self ..,rfl⟩
      exact g (m.symm ▸ y)

theorem Safe.still (w : Safe n κ d₀) (b : Charted n κ χ y)
    (u : Read (orderTag n κ) 0 xs) (m : 0 < d₀ i)
    (p : a₀ ∈ twos (Spin.Fold.fold xs)) : i ∉ a₀.domain := by
  obtain ⟨y,h⟩ := List.mem_filter.mp p
  obtain ⟨c,g,t⟩ := subdomain y
  obtain ⟨ys,zs,rfl⟩ := List.append_of_mem g
  have d := peel_before u
  rw [Read,Nat.zero_add] at d
  have e : Old.area n κ zs.length = a₀.domain := (Set.ext d.1.area).trans t
  exact fun q => w.none_at b d.1.valid (e.symm ▸ q) m (e.symm ▸ of_decide_eq_true h)

end Prefixes
end NR53.Repair.Actual.Middle.Veil
