import NR15.Flag.CalmCrop
import NR15.Canopy.Trim
import NR15.Flag.VirtualBands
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
variable [NeZero n] {mask : Mem Bool}

theorem keep_sorted (s : Canopy.Sorted n μ)
    (ord : ∀ i j, i < j → j < μ.1 → f i < f j)
    (stay : ∀ i < μ.1, f i < ν.1)
    (eq : ∀ i < μ.1, Old.area n ν (f i) = Old.area n μ i)
    (full : ∀ i < ν.1, mask i = true → ∃ j < μ.1, f j = i)
    (up : ∀ k < ν.1, ∀ i < k, mask i = true →
       ∀ x ∈ Old.area n ν i, x ∈ Old.area n ν k → mask k = true)
    (ne : ∀ i < ν.1, (Old.area n ν i).Nonempty) :
    Canopy.Sorted n (Tidy.clip n ν mask) := by
  intro k l _ a b
  obtain ⟨u,d,h,rfl⟩ := covers (mask:=mask) (k:=ν.1) (a.trans b)
  obtain ⟨v,e,j,rfl⟩ := covers (mask:=mask) (k:=ν.1) b
  obtain ⟨p,r,rfl⟩ := full _ d h
  obtain ⟨q,t,rfl⟩ := full _ e j
  have i : p < q := by
    rcases lt_trichotomy p q with y|y|y
    · exact y
    · exact False.elim (by rw [y] at a;exact (lt_irrefl _) a)
    exact False.elim (a.not_ge (saved_at (ord _ _ y r) j).1.le)
  rw [Tidy.zone_exact d h,Tidy.zone_exact e j,eq _ r,eq _ t]
  rcases s p q (by omega) i t with z|⟨z,u,v,c,w,l⟩
  · exact .inl z
  have y := v.trans t
  have g := stay z y
  have z₀ : mask (f z) = true := by
    rcases u.eq_or_lt with rfl|u₀
    · exact h
    obtain ⟨x,hx⟩ := ne _ d
    apply up _ g _ (ord _ _ u₀ y) h x hx
    rw [eq _ r] at hx
    rw [eq _ y]
    exact c hx
  have j₀ : Lens.rank mask (f p) ≤ Lens.rank mask (f z) := by
    rcases u.eq_or_lt with rfl|u₀
    · exact le_rfl
    exact (saved_at (ord _ _ u₀ y) h).1.le
  refine .inr ⟨_,j₀,(saved_at (ord _ _ v t) z₀).1,?_⟩
  rw [Tidy.zone_exact g z₀,eq _ y]
  exact ⟨c,w,l⟩

end NR15.Root.Cargo

