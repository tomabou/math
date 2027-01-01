import FastLDMI.TS2.Probe.Slots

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

def mix (o : Local.Desk K) (p : Place a n m) (z : State a K) (Y : Clock.Msg a K) :
    Pulse (Matrix (Fin n) (Fin m) K) := do
  let U ← scan p Y
  let V ← minor p z
  let b ← ref o.bank
  let t ← invoke (TimeSplit.run b U V)
  ref (Matrix.of t)

theorem mix_ok (w : o.Valid mode a E) (p : Place a n m) (z : State a K)
    (u : Fin m → Clock.Row a K) (i : m ≤ n) (j : n ≤ a) :
    (mix o p z (List.ofFn u)).Ensures (· = product p z u) (100*E*(m+1)) := by
  obtain ⟨y,b⟩ := scan_ok p u
  obtain ⟨r,c⟩ := minor_ok p z
  obtain ⟨_,g,_⟩ := w.limit
  have l := w.wide n m m j (i.trans j) (i.trans j)
  have d := w.space
  have x := Nat.mul_le_mul_right m (show n ≤ E by omega)
  have t := Nat.mul_le_mul_right m (show m ≤ E by omega)
  simp only [mix,Pulse.Ensures,bind_val,bind_time,y,r,ref_time,ref_val,
    invoke_time,TimeSplit.run_eq g.bank]
  exact ⟨rfl,by linarith only [b,c,l,d,x,t,i,j,Nat.zero_le a]⟩

theorem linked_read (v : Linked mode P C D d e x h φ L X p z) :
    Chip.Sensor (X.contact x e) (access p
      (Projection.position (Strip.fin n) (Strip.fin m) p.rim p.first).val
      (product p z (image p d x z))) :=
  access_ok v.total p.heavy v.loc.dense
    (Projection.position_val _ _ v.loc.dense.1 _) v.match_at

def Answers (s : Slots (Fin n)) (mode : Bool) (b k : Fin n) (B : Clock.Surface n K)
    (f : Clock.Row n K) (j : Local.Change (Fin n) K n) :=
  ∃ w, Local.allowed mode s w ∧ Local.Answer s b k w B f j

end Probe

end
end FastLDMI.TS2
