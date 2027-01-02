import NR15.Flag.Calm
import NR15.Root.MdClipped
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Nested.Cut NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15 NR15.Root NR15.Root.Cargo NR15.Root.Mid NR15.Root.Slice
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n p r d N H a b M m t B v x : ℕ}
  {μ ν : Replace.Packet F} {lit : Mem Bool} {f : ℕ → ℕ}


open Lens
variable {mask : Mem Bool} {u k : ℕ}

theorem covers (h : u < Lens.rank mask k) :
    ∃ l < k, mask l = true ∧ Lens.rank mask l = u := by
  have y := enumerate_spec mask k
  obtain ⟨a,b⟩ := y.valid _ h
  exact ⟨_,a,b,y.inject _ (saved_at a b).1 _ h (saved_at a b).2⟩

theorem LightOrder.crop [NeZero n] (s : LightOrder n μ lit N H a)
    (ne : ∀ i < μ.1, (Old.area n μ i).Nonempty)
    (tree : ∀ i j, i ≤ j → j < μ.1 → ∀ x ∈ Old.area n μ i, x ∈ Old.area n μ j →
      Old.area n μ i ⊆ Old.area n μ j)
    (down : ∀ k < μ.1, mask k = true → ∀ i < k, ∀ x ∈ Old.area n μ i, x ∈ Old.area n μ k →
       mask i = true) :
    LightOrder n (Tidy.clip n μ mask) lit N H a := by
  intro o h main u k l r i j ij ik jk
  obtain ⟨z,zo,zh,rfl⟩ := covers (mask:=mask) (k:=μ.1) h
  obtain ⟨p,b,b₀,rfl⟩ := covers (mask:=mask) (k:=μ.1) (i.bound.trans_le r)
  obtain ⟨q,c,c₀,rfl⟩ := covers (mask:=mask) (k:=μ.1) (j.bound.trans_le r)
  have d : p < q := by
    rcases lt_trichotomy p q with w|w|w
    · exact w
    · exact False.elim (by rw [w] at ij;exact (lt_irrefl _) ij)
    exact False.elim (ij.not_ge (saved_at w c₀).1.le)
  unfold heavy at main
  rw [Tidy.zone_exact zo zh] at main ik jk
  rw [Tidy.zone_exact b b₀] at ik ⊢
  rw [Tidy.zone_exact c c₀] at jk ⊢
  have off := i.end_at _ ij j.bound
  rw [Tidy.zone_exact b b₀,Tidy.zone_exact c c₀] at off
  have a : q < z := by
    by_contra! v
    obtain ⟨x,x₀⟩ := ne _ c
    obtain ⟨y,y₀⟩ := ne _ b
    exact Set.disjoint_left.mp off y₀ (tree _ _ v c x (jk x₀) x₀ (ik y₀))
  refine s z zo main c ⟨Nat.lt_succ_of_lt d,?_⟩ (Cedar.terminal _ _ q) d ik jk
  intro t v t₀
  apply Set.disjoint_left.mpr
  intro x xp xt
  have e : t ≤ q := Nat.lt_succ_iff.mp t₀
  have w := down _ zo zh _ (e.trans_lt a) x xt (ik xp)
  have g : Lens.rank mask t < u := by
    rcases e.eq_or_lt with rfl | v₀
    · exact j.bound
    exact (saved_at v₀ w).1.trans j.bound
  have y := i.end_at _ (saved_at v b₀).1 g
  rw [Tidy.zone_exact b b₀,Tidy.zone_exact (e.trans_lt c) w] at y
  exact Set.disjoint_left.mp y xp xt

end NR15.Root.Cargo

