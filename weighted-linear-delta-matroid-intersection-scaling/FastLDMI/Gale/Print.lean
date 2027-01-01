import FastLDMI.Gale.Filter

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f : V → K} {n m b : ℕ}
open Arms.Coordinates
open Dag Scalar Scan Arms.ScanView
variable {D : Scan.Data V K} {T : Scan.State V K} {x : V → K} {d : Axis V}
    {H : Finset V} {l r : List V} {p : V} {P : List (Site V K)}


def normal (d : Axis V) (T : Scan.State V K) (x : V → K) (i : V) : Measured (V → K) :=
  let y := Pulse.tab d fun j => do
    let b ← Pulse.equal d j i
    Pulse.test b (fun _ => Pulse.ref (1:K)) (fun _ => Pulse.ref 0)
  let c := steps [.read,.read,.read,.read,.jump,.read,.write]
  if T.mode i = .pin then ⟨y.val,c+y.time⟩ else ⟨x,c⟩

omit [Fintype V] in
theorem normal_val (d : Axis V) (T : Scan.State V K) (x : V → K) (i : V) :
    (normal d T x i).result = if T.mode i = .pin then Star.unitVec K i else x := by
  unfold normal
  split
  · ext j
    simp [Pulse.tab_val,Pulse.equal,Pulse.test_val,Star.delta,eq_comm]
  rfl

omit [Fintype V] in
theorem normal_le (d : Axis V) (T : Scan.State V K) (x : V → K) (i : V) :
    (normal d T x i).time ≤ 11 + d.len*11 := by
  unfold normal
  split
  · exact Nat.add_le_add_left (Pulse.tab_le d (n := 7) (fun j => by
      simp only [Pulse.bind_time,Pulse.equal,Pulse.test_time,Pulse.ref_time,ite_self]
      decide)) 7 |>.trans (by omega)
  simp only [steps,List.length_cons,List.length_nil];omega

def print (d : Axis V) (T : Scan.State V K) (x : V → K) (i : V) : Measured (Site V K) :=
  let a := write (fun j => ⟨decide (T.tag j = i),steps [.read,.read,.read,.jump,.write]⟩)
    d.indices
  let w := normal d T x i
  ⟨⟨a.result.toFinset,i,w.result⟩,a.time + w.time +
    steps [.read,.jump,.read,.read,.read,.jump,.read,.write,.write,.write]⟩

theorem print_val (d : Axis V) (D : Data V K) (T : Scan.State V K) (i : V) :
    (print d T (T.label D) i).result = site D T i := by
  have z : (d.indices.filter (fun j => decide (T.tag j = i))).toFinset = zone T i :=
    by ext; simp [d.contains]
  simp only [print,write_val,normal_val,z,site]

omit [Fintype V] in
theorem print_le (d : Axis V) (T : Scan.State V K) (x : V → K) (i : V) :
    (print d T x i).time ≤ 40*(d.len+1) := by
  have h := write_time (p := fun j => ⟨decide (T.tag j = i),
    steps [.read,.read,.read,.jump,.write]⟩) d.indices (b := 5) (fun _ => le_rfl)
  have w := normal_le d T x i
  change _ + _ + 10 ≤ _
  change _ ≤ 3 + d.len*(5+16) at h
  omega


end
end FastLDMI.Gale
