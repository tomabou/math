import NR15.Shoal.Foot
import NR53.TieLabMidReceiptRelay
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
open NR53.Skew NR53.Skew.Hubs
variable {Y₀ : Atlas F} {T cap : ℕ}
set_option maxHeartbeats 920000 in
theorem anytime (b : Targeted τ A c L J l s out ν)
    (e : Challenge τ A c L J l v d old newer labels T cap z x K M)
    (u : Exterior (currentPin n z) (evalAt n z.1.1.1.2) K)
    (a : Corrected (destination ν s out) (currentPin n z)
      (evalAt n z.1.1.1.2) (piles n z) K D Y₀)
    (f : Rates (Branched.layout τ) J (s.newCost p c) L (s.run.start n))
    (m : Measured n (k) Y₀.1) (j : readColors n out.1 = rowBits n s.rows) :
    Receipt τ A (s.newCost p c) L J l s.input.1 s.rows (k) Y₀.1 (settleTable n Y₀.1 out.1) := by
  obtain ⟨N,v₀,y⟩ := a.table
  have h : Recording.label ν = Recording.label τ := by
    funext i
    simp only [Recording.label,Reprice.Task.name,Reprice.Task.snd,b.place]
  have w : Roots (Recording.label ν) (currentPin n Y₀.1) (shade n Y₀.1)
      (evalAt n Y₀.1.1.1.1.2) (piles n Y₀.1) (transport D K) N := roots_of_level v₀
  rw [h] at w
  have k := leaf_total (x:=out.1) m v₀.typed
  refine ⟨a.width,a.bound,v₀.typed,m,e.separate.preserved e.roots.valid a,
    ⟨_,_,w,y.symm,a.exterior u⟩,⟨b.holds.names,b.holds.mask,b.holds.form,?_⟩,b.twin,k,j⟩
  change Rates _ _ _ _ (leafValues n (settleTable n Y₀.1 out.1))
  rw [k]
  exact b.charges e a f


theorem Material.colors (a₀ : Material τ A c L J l z x s labels solver X W u B ν G D) :
    readColors n (s.changes solver).1 = rowBits n s.rows := by

  obtain ⟨_,_,_,_,_,y⟩ := a₀.lower.low.board
  have t := y.colors
  rw [row_bits,a₀.lower.showAt.rows] at t
  exact t

theorem Material.rates (a₀ : Material τ A c L J l z x s labels solver X W u B ν G D)
    (q : Observe J (chosen p s.input.old) (chosen p s.input.next)) :
    Rates (Branched.layout τ) J (s.newCost p c) L (s.run.start n) := by
  obtain ⟨_,_,_,_,h,_⟩ := a₀.lower.low.board
  exact h.rates q

theorem Material.receipt {b₁ : Bank.New F n}
    (a₀ : Material τ A c L J l z' x s labels solver (source τ z x old newer P H) W u B ν G D)
    (e : Challenge τ A c L J l v d old newer labels T cap z x K M)
    (r : Exterior (currentPin n z) (evalAt n z.1.1.1.2) K)
    (q : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (j : Bank.Good (destination ν s (s.changes solver)) (Descent.initial (source τ z x old newer P H) K) b₁)
    (v₀ : Measured n k b₁.state) :
    Receipt τ A (s.newCost p c) L J l s.input.1 s.rows k b₁.state
      (settleTable n b₁.state (s.changes solver).1) := by
  obtain ⟨V,h⟩ := j.holds
  exact anytime (Y₀:=(b₁.state,V)) a₀.target e r h (a₀.rates q) v₀ a₀.colors


end NR15.Shoal
