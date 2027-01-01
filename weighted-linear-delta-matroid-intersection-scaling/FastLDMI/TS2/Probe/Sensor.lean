import FastLDMI.TS2.Probe.Scan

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

variable {π : Fin n → Fin m}

def access (p : Place a n m) (π : Fin n → Fin m)
    (Y : Matrix (Fin n) (Fin m) K) (i j : Fin n) := do
  let l ← read π j
  let b ← read p.rim l
  let yes ← Pulse.equal (Strip.fin n) j b
  test yes (fun _ => cell Y i l) fun _ => do
    let k ← read π i
    let t ← read p.rim k
    let q ← Pulse.equal (Strip.fin n) i t
    test q (fun _ => do let y ← cell Y j k;Pulse.fneg y) (fun _ => ref 0)

theorem access_time (p : Place a n m) (π : Fin n → Fin m)
    (Y : Matrix (Fin n) (Fin m) K) (i j : Fin n) : (access p π Y i j).time ≤ 64 := by
  simp only [access,bind_time,bind_val,Pulse.equal,Pulse.read,cell_time,ref_time,
    test_time,Pulse.fneg]
  split_ifs <;> omega

theorem access_ok {f : Fin n → K} (t : s.Total B f) (b : Fin n)
    (q : Chip.Dense s b p.rim) (u : Function.LeftInverse π p.rim)
    (w : ∀ i j, Y i j = B i (p.rim j)) : Chip.Sensor B (access p π Y) := by
  refine ⟨?_,access_time p π Y⟩
  have r (j : Fin n) (n : j ≠ p.rim (π j)) : s.hub j = b := by
    refine ((off_rim (s:=s) (h:=b) (i:=j)).mp ?_).1
    intro a
    obtain ⟨i,rfl⟩ := q.mem.mp a
    exact n (by rw [u])
  intro i j
  simp only [access,bind_val,Pulse.equal,Pulse.read,cell_val,ref_val,
    test_val,Pulse.fneg,decide_eq_true_eq]
  split_ifs with l k
  · exact (w i _).trans (congrArg (B i) l.symm)
  · rw [w,←k]
    exact (t.alt.2 i j).symm
  exact (t.off i j ((r _ k).trans (r _ l).symm)).symm

end Probe

end
end FastLDMI.TS2
