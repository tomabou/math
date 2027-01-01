import FastLDMI.Prefer.Stub

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Prefer
open Polar Arbor Unroll Replay MM MM.Schur TimeSplit Response
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n k : ℕ} {P Q : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {e : V ≃ Fin n} {R : Matrix (Fin k) V K} {w : Path P D s}
  {o : Adapt.Output K k n} {t : ℕ}
open Pulse Redo
variable {v : Axis V} {ε S U B C : ℝ} {T : Kernels} {M N u H a : ℕ}

theorem record_time (v : Axis V) (e : V ≃ Fin n) (s : Fin k → Event V K) (o : Adapt.Output K k n)
    (c : k ≤ n) : (record v e s o).time ≤ 128*(n+1)^2 := by
  have b := tab_le (slots k) (act_time v e o)
  have d := tab_le v (p:=fun i => ref i) (n:=1) (fun _ => le_rfl)
  have r := tab_le v (p:=fun _ => tab v fun _ => ref (0:K))
    (fun _ => tab_le v (n:=1) fun _ => le_rfl)
  have y := roll_le (List.finRange k) [] Pulse.cons (line_time v e s o (tab (slots k) (act v e o)).val
    (tab v fun i => ref i).val (Matrix.of (tab v fun _ => tab v fun _ => ref (0:K)).val))
    (m:=5) (fun _ _ => le_rfl)
  simp only [record,bind_time,ref_time,slots_len,size v e,List.length_finRange] at *
  nlinarith [Nat.mul_le_mul_right n c]

def heads (e : V ≃ Fin n) (s : Fin k → Event V K) :=
  tab (slots k) fun i => do
    let a ← read s i
    let b ← ref a.hub
    read e b

theorem heads_time (e : V ≃ Fin n) (s : Fin k → Event V K) :
    (heads e s).time ≤ 4+k*13 := by
  exact (tab_le (slots k) (n:=9) (p:=fun i => do let a ← read s i; let b ← ref a.hub; read e b)
    (fun _ => le_rfl)).trans (by rw [slots_len])

variable [DecidableEq K]
def control (pos : 0 < n) (e : V ≃ Fin n) (s : Fin k → Event V K) (x : Inputs K k n) := do
  let v ← heads e s
  let f ← ref x.rows
  let z ← ref x.zones
  let l ← ref x.lengths
  let q ← ref x.prices
  calculate pos v f z l q

theorem controlled (p : Switch P Q D) (d : Answers w R) (h : (limits e s).Bounded H) (pos : 0 < n) :
    (control pos e s (inputs w Q e R)).Ensures (Plan Q w e R)
      (16+k*13+Tier.Forced.calcFee n k H) := by
  obtain ⟨r,b⟩ := calculate_spec (ordered w e) (d.support p e) (d.nonzero p e) pos
    (hubs s e) (lengths s) (Response.initial w e) h
  refine ⟨⟨p,d,r.done,fun i => r.prefer _ i.isLt⟩,?_⟩
  have g := heads_time e s
  have z : (heads e s).val = hubs s e := rfl
  simp only [control,inputs,bind_time,ref_time,ref_val,z]
  omega

end
end FastLDMI.Prefer
