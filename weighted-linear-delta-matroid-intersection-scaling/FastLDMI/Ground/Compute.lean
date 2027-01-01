import FastLDMI.Ground.Read

/-! # Charge for all inverse blocks -/
open Matrix Finset LDMI
namespace FastLDMI.Ground.Code
open Polar Arbor Unroll Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {p m : V → V} {L : Matrix V V K}

def det (L : Matrix V V K) (i j : V) := do
  let a ← cell L i i
  let b ← cell L j j
  let c ← cell L i j
  let d ← cell L j i
  let x ← fmul a b
  let y ← fmul c d
  fsub x y

omit [DecidableEq K] [DecidableEq V] in
theorem det_val (L : Matrix V V K) (i j : V) : (det L i j).val = minor L i j := rfl

omit [DecidableEq K] [DecidableEq V] in
theorem det_time (L : Matrix V V K) (i j : V) : (det L i j).time = 43 := rfl

def invEntry (v : Axis V) (p : V → V) (L : Matrix V V K) (i j : V) := do
  let h ← read p i
  let a ← equal v h i
  let b ← equal v i j
  test a (fun _ =>
    test b (fun _ => do
      let x ← cell L i i
      finv x) (fun _ => ref 0)) fun _ => do
    let u ← det L i h
    let z ← finv u
    let w ← test b (fun _ => cell L h h) fun _ => do
      let x ← cell L i j
      fneg x
    fmul w z

theorem invEntry_val (v : Axis V) (p : V → V) (L : Matrix V V K) (i j : V) :
    (invEntry v p L i j).val = inverse p L i j := by
  simp only [invEntry,bind_val,Pulse.read,equal,test_val,decide_eq_true_eq,cell_val,
    finv_val,ref_val,det_val,fneg,fmul,inverse,of_apply]

theorem invEntry_time (v : Axis V) (p : V → V) (L : Matrix V V K) (i j : V) :
    (invEntry v p L i j).time ≤ 84 := by
  have r := finv_le (L i i)
  have t := finv_le (minor L i (p i))
  simp only [invEntry,bind_time,Pulse.read,equal,test_time,cell_time,
    cell_val,ref_time,det_time,det_val,fneg,fmul]
  split <;> split <;> omega

def inv (v : Axis V) (p : V → V) (L : Matrix V V K) := fill v v (invEntry v p L)

theorem inv_time (v : Axis V) (p : V → V) (L : Matrix V V K) :
    (inv v p L).time ≤ 6+v.len*(8+v.len*88) := fill_time v v (invEntry_time v p L)

theorem inv_val [Fintype V] (v : Axis V) (w : Small p m) (u : IsUnit L.det)
    (l : LocalTo m L) : (inv v p L).val = L⁻¹ := by
  rw [← w.inv_eq l u]; ext; exact invEntry_val ..

def turned (v : Axis V) (D : Finset V) (L R : Matrix V V K) :=
  fill v v fun i j => do
    let z ← bit D i
    test z (fun _ => cell R j i) (fun _ => cell L i j)

omit [Field K] [DecidableEq K] in
theorem turned_time (v : Axis V) (D : Finset V) (L R : Matrix V V K) :
    (turned v D L R).time ≤ 6+v.len*(8+v.len*17) := by
  apply fill_time (n:=13)
  intro i j; simp [bind_time,bit,test_time]

omit [DecidableEq K] in
theorem turned_val [Fintype V] (v : Axis V) (D : Finset V) (L : Matrix V V K) :
    (turned v D L L⁻¹).val = Ground.turn D L := by
  simp only [turned,fill_val,bind_val,bit,test_val,decide_eq_true_eq,cell_val,Ground.turn]

end
end FastLDMI.Ground.Code
