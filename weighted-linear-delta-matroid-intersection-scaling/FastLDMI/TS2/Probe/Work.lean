import FastLDMI.TS2.Probe.Run

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Probe

open Physical Compress
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m E : ℕ} {d : Fin a → V} {e : Fin n → V}
    {X : Info V K} {p : Place a n m} {z : State a K}
    {s : Slots (Fin n)} {B : Clock.Surface n K} {Y : Matrix (Fin n) (Fin m) K}
    {u : Fin m → Clock.Row a K} {r : Clock.Row a K}
    {o : Local.Desk K}

variable {v : Linked mode P C D d e x h φ L X p z}

variable [DecidableEq K]

def work (o : Local.Desk K) (mode : Bool) (p : Place a n m)
    (z : State a K) (Y : Clock.Msg a K) :=
  Pulse.inspect Y (fun _ => ref .vacant) (phase o mode p z)

theorem inspected {U W : Type} (g : U → List U → Pulse W)
    (f : Unit → Pulse W) (x : U) (xs : List U) (Q : W → Prop) (c : ℕ)
    (h : (g x xs).Ensures Q c) : (Pulse.inspect (x::xs) f g).Ensures Q (4+c) :=
  ⟨h.1,Nat.add_le_add_left h.2 4⟩

theorem work_ok (w : o.Valid mode a E) (v : Linked mode P C D d e x h φ L X p z) :
    (work o mode p z (Clock.replies z.grade (raw p d x h φ))).Ensures
      (Answers (p.slots X e) mode p.heavy p.root (X.contact x e) (X.probe x e p.root φ))
      (4+1600*E*(m+2)) := by
  rw [work,response]
  exact inspected (phase o mode p z) (fun _ => ref .vacant) _ _ _ _ (phase_ok w v)

end Probe

end
end FastLDMI.TS2
