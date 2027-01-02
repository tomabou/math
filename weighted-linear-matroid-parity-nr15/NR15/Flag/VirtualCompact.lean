import NR15.Flag.VirtualProjections
import NR15.Root.MdRibbon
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


open NR53.Wedge.Spin.Fold NR53.Branched.Reduce NR53.Branched.Reduce.Peel
namespace Overlay
variable (u : Overlay n μ ν π π₁ f I) [NeZero n]
include u

theorem aligned {x : Slip F (Fin n)} {a : Bands.Stamp n}
    (v : Has (orderTag n (clip n ν m)) k x)
    (t : l < μ.1) (e : f l = Tidy.pos m ν.1 k) (p : AtRank n μ l a) :
    (∀ i, i ∈ x.domain ↔ i ∈ a.1) ∧ x.center = a.2 := by
  have q : k < idx m ν.1 := v.valid
  have d : Old.area n (clip n ν m) k = Old.area n μ l := by
    rw [Tidy.zone q,← e,u.area t]
  refine ⟨fun i => (v.area i).symm.trans ?_,?_⟩
  · change i ∈ Old.area n (clip n ν m) k ↔ _
    rw [d,← p.area]
    rfl
  have c : ((clip n ν m).2.1.2 k).1 = x.center.val := v.pin
  rw [Tidy.flag q,← e,u.flags l t] at c
  exact Fin.ext (c.symm.trans p.pin)

theorem adjacent (v : Separate n μ ν f m) (w : Bands.Compact n lit μ) :
    Weave.Adjacent (orderTag n (clip n ν m)) (Bands.colors n lit) := by
  obtain ⟨s,vs,⟨len,q⟩,g,d⟩ := w
  intro k a b p y i _ s e
  have h : k+1 < idx m ν.1 := y.valid
  have y₀ : a.center ∈ Old.area n (clip n ν m) k := (p.area _).mpr i
  have y₁ : a.center ∈ Old.area n (clip n ν m) (k+1) := (y.area _).mpr (s i)
  obtain ⟨k₀,k₁,j,h₁,e₀,e₁⟩ := u.share v (Nat.lt_succ_self _) h y₀ y₁
  obtain ⟨x,z,t,m₀,l⟩ := pair_rank q j (h₁.trans_eq len)
  obtain ⟨a₀,a₁⟩ := u.aligned p (j.trans h₁) e₀ m₀
  obtain ⟨b₀,b₁⟩ := u.aligned y h₁ e₁ t
  have r := (g.pair l ((b₀ _).mp (s i)) ((a₀ _).mp i)).2
    (g.live (l.subset (by simp)) (d _ (l.subset (by simp)))).2.1 (by
      intro i h v
      exact (a₀ _).mp (e i ((b₀ _).mpr h) v))
  rw [a₁,b₁]
  exact r

theorem compact {π₀ : Fin n → ℤ} {c₀ : Upper (Fin n)} {ν₀ : Replace.Packet F} {b₀ : Bool}
    (v : Separate n μ ν f m) (w : Bands.Compact n lit μ) (e : ν₀ = clip n ν m)
    (t : Reduce.Peel.Wide n ν)
    (g : Upper.Kept (orderTag n ν₀).Known b₀ 0 c₀ θ π₀ p (signs (Bands.colors n lit)) Q A)
    (l : ν₀.1 = c₀.nodes) (y : Ripe c₀) (x : c₀.FitsLeaves π₀ (signs (Bands.colors n lit))) :
    Bands.Compact n lit ν₀ := by
  subst ν₀
  apply Weave.compact (u.adjacent v w) _ g l y x
  intro k h
  change ¬Tiny (Old.area n (clip n ν m) k)
  rw [Tidy.zone h]
  exact t _ (listed m h).1

end Overlay

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry

