import FastLDMI.Global.Cache.Trace
import FastLDMI.Global.High
import FastLDMI.Tier.Install.Visible
import FastLDMI.Canopy.Main

/-! # Initializing the empty pivot mask, mate array and execution graph -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Cache
open Polar Arbor Unroll Replay Response MM MM.Schur Pulse Redo
noncomputable section
variable {T I W V K : Type} [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq I] [DecidableEq V] [Field K] [DecidableEq K]
  {n k : ℕ} {P Q : Arbor.Input V K} {D : Finset V} {s : Fin k → Event V K}
  {w : Unroll.Path P D s} {e : V ≃ Fin n} {d : Axis V}
  {A : Store V K} {L X : Matrix V V K} {S U B C ε : ℝ} {g : Kernels} {N M u a H : ℕ}

def blank (d : Axis V) := Pulse.mask d fun _ => ref false

theorem blank_val (d : Axis V) : (blank d).val = ∅ := by
  ext i
  simp only [blank,mask_val,Axis.mem_bits,ref_val,Bool.false_eq_true,notMem_empty]

theorem blank_le (d : Axis V) : (blank d).time ≤ 4+d.len*5 :=
  mask_le d (n:=1) (fun _ => le_rfl)

abbrev Raw (T I K : Type) := Store (Axes T I) K × LDMI.Mat (Axes T I) K

def execute (v : Axis (Axes T I)) (g : Kernels) (x : Raw T I K) := do
  let S ← Pulse.fst x
  let A ← Pulse.snd x
  let B ← ref (Matrix.of A)
  let p ← Tier.Install.partners v
  let D ← blank v
  run v g p B D S

def task (v : Axis (Axes T I)) (g : Kernels) :
    Scaling.Task (Raw T I K) (Square T I K) :=
  fun x y t => y = (execute v g x).val ∧ t = (execute v g x).time

theorem deterministic (v : Axis (Axes T I)) (g : Kernels) :
    Scaling.Task.Deterministic (task (K:=K) v g) :=
  fun a b => ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

def cost (B C ε : ℝ) (N n u : ℕ) :=
  32*(n+1)^2 + runCost B C ε N n u

private theorem enough {c : ℕ} :
    2+1+(2+1+(2+(4+n*16+1+(4+n*5+1+c)))) ≤ 32*(n+1)^2 + c := by
  nlinarith only [Nat.zero_le n,Nat.zero_le (n^2)]

variable {v : Axis (Axes T I)} {y : Numeric.Face T I K} {X : Store (Axes T I) K}
theorem execute_ok (r : Scale g ε S U B C v.len v.len N H M u a)
    (p : Alt y.chart.mat) (o : Tier.Panel.Ordinary y X) :
    (execute v g (X,y.chart.mat)).Ensures (FullTable y X) (cost B C ε N v.len u) := by
  obtain ⟨L,f⟩ := o.forest
  have a₀ := Harvest.Code.nilPivot (P:=plant y.chart) p X.q
  have e := run_spec r a₀ f
  unfold execute
  apply Ensures.mono (n:=2+1+(2+1+(2+(4+v.len*16+1+(4+v.len*5+1+runCost B C ε N v.len u)))))
  · apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    apply local_read
    apply Pulse.fixed (Tier.Install.partners_val v) (Tier.Install.partners_time v)
    apply Pulse.fixed (blank_val v) (blank_le v)
    exact e.post (fun _ u => ⟨_,f,u⟩)
  exact enough

end
end FastLDMI.Global.Cache
