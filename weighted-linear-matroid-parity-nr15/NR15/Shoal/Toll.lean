import NR15.Shoal.Revised
import NR15.Shoal.Pulse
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

theorem toll (b : Targeted τ A c L J l s out ν)
    (w : MarkedUpdate τ ν z K s out G D labels)
    (r : Rates (Branched.layout τ) J (s.newCost p c) L (s.run.start n)) :
    Tolls ν (s.run.start n) := by
  intro k
  refine Eq.trans ?_ (b.charged k)
  simp only [Reprice.Task.fst,Reprice.Task.snd,b.place]
  cases k with
  | inl a => exact (r.pair a).trans (b.holds.cost.pair a).symm
  | inr a =>
    exact congrArg₂ (· + ·) (w.stable _ (Restart.unit_out τ a)) (w.stable _ (Restart.gate_out τ a))

theorem common (b : Targeted τ A c L J l s out ν)
    (w : MarkedUpdate τ ν z K s out G D labels)
    (a : BoardReady τ A (s.oldCost p c) L J l s α q A₀)
    (m : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (u : X.hit = hits (Branched.layout τ) s.input.old s.input.next)
    (h : X.root = Recording.label τ) (f : X.color = rowBits n s.rows)
    (v : s.run.old n = leafPrice n X.start) :
    Peak.Common X (destination ν s out) G := by
  refine ⟨?_,f,rfl,toll b w (a.rates m),?_,?_,w.move.unit,?_⟩
  · rw [h]
    funext i
    simp only [destination,Recording.label,Reprice.Task.snd,Reprice.Task.name,b.place]
  · intro i;rw [← v];exact near a i
  · rw [← v,u];exact fun _ e => inside a e
  rw [h]
  exact inside_pair w.move


end NR15.Shoal
