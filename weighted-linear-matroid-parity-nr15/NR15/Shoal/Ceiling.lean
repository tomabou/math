import NR15.Shoal.Share

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}

def extra (p : ℕ) (old newer : Mem Bool) : ℕ :=
  56*(chosen p old ∆ chosen p newer).card+8

variable {b₁ : Bank.New F n}

set_option maxHeartbeats 950000 in
theorem limited (e : Challenge τ A c L (chosen p newer) l v d old newer labels b o z x K M)
    (tr : Bridge.History τ A L c (chosen p old) (chosen p newer) (evalAt n z.1.1.1.2)
      M (readable n x))
    (r : Exterior (currentPin n z) (evalAt n z.1.1.1.2) K)
    (q : Bank.Good (destination ν s out) (Descent.initial (source τ z x old newer P H) K) b₁)
    (f : Peak.Fit (source τ z x old newer P H) (destination ν s out) G
      (Descent.initial (source τ z x old newer P H) K) b₁)
    (move : BasisMove (Branched.layout τ) G)
    (place : ν.place = τ.place)
    (m₀ : Receipt τ A (markedCost c (chosen p newer)) L (chosen p newer) l v d k b₁.state
      (settleTable n b₁.state out.1)) :
    Deposit.Surcharge (source τ z x old newer P H) b₁ (extra p old newer) := by
  obtain ⟨N,r₀,y,cr,g₀,h,ex⟩ := view e place q f r
  obtain ⟨Y,α,u₀,t⟩ := tr.receipt (x:=settleTable n b₁.state out.1) move cr y h
    m₀ r₀ g₀ ex e.holds.cost
  refine ⟨Y,α,cover u₀,?_⟩
  simp only [extra,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact t

theorem lift {X₀ : Type} [Fintype X₀]
    {a₀ a₁ : Bank.Old F n} {b₀ : Bank.New F n}
    {g : Target F X₀ n} {book : Mem Chain.Strip} {fee cost : ℕ}
    {miss : List (Fin n) → ℕ} {L : List (Ridge.Stroke F n)}
    (a : Ascent.Rise X g book 0 a₁ a₀ k t b₀ b₁ L cost fee miss)
    (r : Peak.Common X g G) (f : Peak.Fit X g G a₀ b₀) : Peak.Fit X g G a₁ b₁ := by
  have w : Reach.Cover X (Finset.univ : Finset (Fin n)).toList :=
    fun _ _ _ _ => Finset.mem_toList.mpr (Finset.mem_univ _)
  exact (Peak.spend r a w f).1


end NR15.Shoal
