import FastLDMI.Pulse.Matrix
import FastLDMI.Ground.Turn

/-! # Reading leaf bases after the downward pass -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Ground.Code
open Polar Arbor Unroll Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {P Q : Input V K} {D : Finset V} {x : Stripe V K} {L : Matrix V V K}

def extract (z : Twig V K) (i j : V) := do
  let u ← eval (K:=K) (.atom .unpack) z
  view u (fun _ => ref 1) fun v =>
    view v (fun p => do
      let B ← fst p
      cell B i j) (fun _ => ref 0)

omit [DecidableEq V] in
theorem extract_le (z : Twig V K) (i j : V) : (extract z i j).time ≤ 26 := by
  cases z <;> simp [extract,eval,Micro.Code.time,Micro.Atom.time,view,unpack,Sum.elim,fst]

def leaf (v : Axis V) (x : Stripe V K) (i j : V) := do
  let m ← ref x.m
  let h ← read m i
  let k ← read m j
  let t ← equal v k h
  test t (fun _ => do
    let a ← ref x.nodes
    let r ← read a h
    extract r i j) (fun _ => ref 0)

theorem leaf_le (v : Axis V) (x : Stripe V K) (i j : V) : (leaf v x i j).time ≤ 48 := by
  have e := extract_le (x.nodes (x.m i)) i j
  simp only [leaf,bind_time,ref_time,ref_val,Pulse.read,equal,test_time]
  split <;> omega

def sheet (v : Axis V) (x : Stripe V K) := fill v v (leaf v x)

theorem sheet_time (v : Axis V) (x : Stripe V K) :
    (sheet v x).time ≤ 6+v.len*(8+v.len*52) := fill_time v v (leaf_le v x)

theorem sheet_val (v : Axis V) (a : Valid P D x L) (b : Bottom x) :
    (sheet v x).val = L := by
  ext i j
  simp only [sheet,fill_val,of_apply,leaf,bind_val,ref_val,Pulse.read,equal,test_val,
    decide_eq_true_eq]
  split
  next g =>
    have h := a.real i
    generalize t : x.nodes (x.m i) = w at h ⊢
    cases h with
    | fork => exact (b i _ _ _ _ t).elim
    | point p =>
      exact (show L i j = 1 by
        calc
          L i j = L (x.m i) (x.m i) :=
            congrArg₂ L ((p.singleton _).mp rfl) ((p.singleton _).mp g)
          _ = 1 := p.read).symm
    | pair p => exact (p.read _ _ rfl g).symm
  exact (a.block.zero (Ne.symm (by assumption))).symm

end
end FastLDMI.Ground.Code
