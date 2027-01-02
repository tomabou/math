import NR15.Flag.Calm
import NR15.Canopy.Trim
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


theorem LightOrder.embed (s : Canopy.Sorted n μ)
    (ord : ∀ i j, i < j → j < μ.1 → f i < f j)
    (eq : ∀ i < μ.1, Old.area n ν (f i) = Old.area n μ i)
    (full : ∀ i < ν.1, ¬heavy n ν lit (Slice.sort N H a) i → ∃ j < μ.1, f j = i)
    (ne : ∀ i < ν.1, (Old.area n ν i).Nonempty) :
    LightOrder n ν lit N H a := by
  intro o h main u k l r i j ij ik jk
  obtain ⟨p,b,rfl⟩ := full k (i.bound.trans_le r)
    (fun v => main (upward _ _ ik v))
  obtain ⟨q,c,rfl⟩ := full l (j.bound.trans_le r)
    (fun v => main (upward _ _ jk v))
  have d : p < q := by
    rcases lt_trichotomy p q with w|w|w
    · exact w
    · exact False.elim (by rw [w] at ij;exact (lt_irrefl _) ij)
    exact False.elim (ij.not_ge (ord _ _ w b).le)
  obtain ⟨w,x⟩ := ne _ (i.bound.trans_le r)
  have y := x
  rw [eq _ b] at y
  rw [eq _ b,eq _ c]
  rcases s p q (by omega) d c with w₀|⟨z,u,v,e,_,y₀⟩
  · exact False.elim (Set.disjoint_left.mp (i.end_at _ ij j.bound) x
      (by rw [eq _ c];exact w₀ y))
  have h : p = z := u.eq_or_lt.resolve_right (fun l =>
    Set.disjoint_left.mp (i.end_at _ (ord _ _ l (v.trans c)) ((ord _ _ v c).trans j.bound)) x
      (by rw [eq _ (v.trans c)];exact e y))
  rw [h]
  exact y₀

end NR15.Root.Cargo

