import FastLDMI.TS2.Branch.Apply

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Branch

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D U F : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {p : Place a n m} {z y z₀ : State a K}

variable {Z : Sparse.Patch (Fin n) K r} {t : Fin r → Fin n} {π : Fin n → Fin r}
    {w : Fin n → ℕ} {o : Local.Desk K} {E : ℕ}

variable {u : Atlas.Linked mode P C D d γ e x h φ L p z}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

def action (o : Local.Desk K) (mode : Bool) (p : Place a n m)
    (Y : Clock.Msg a K) (z : State a K) := do
  let _ ← ref true
  let _ ← ref n
  let _ ← ref m
  let _ ← ref p
  let q ← Probe.work o mode p z Y
  applyChange o p z q

theorem action_ok (a₀ : o.Valid mode a E) (u : Atlas.Linked mode P C D d γ e x h φ L p z)
    (v : Atlas.Grid D d γ) (b : Arbor.Branch P C h q M l φ x L) (c : Alt P.mat) (n₀ : Honest P) :
    (action o mode p (Clock.replies z.grade (Probe.raw p d x h φ)) z).Ensures
      (Good mode P C d γ h q M z m) (5000*E*(m+2)) := by
  have h' : 2+(2+(2+(2+(4+1600*E*(m+2)+1+3000*E*(m+2))))) ≤ 5000*E*(m+2) := by
    linarith only [a₀.space,Nat.zero_le (E*m),Nat.zero_le a]
  unfold action
  apply Pulse.Ensures.mono _ h'
  iterate 4 apply Pulse.local_read
  apply Pulse.Ensures.then_do (Probe.work_ok a₀ u)
  rintro _ ⟨w,d,F,π,Z,rfl,y⟩
  exact apply_some a₀ u v b c n₀ d y

end Branch

end
end FastLDMI.TS2
