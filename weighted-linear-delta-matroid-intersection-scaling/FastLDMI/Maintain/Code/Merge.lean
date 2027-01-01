import FastLDMI.Maintain.Code.Branch

/-! # Dense leaf readout and merge flags in quadratic time -/
open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Arbor.Code
open Polar Motion Micro Micro.Code
noncomputable section
variable {V K : Type} [Field K] [DecidableEq K] [DecidableEq V] [Fintype V]

def reread (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (512*(d.len+1)^2) (fun x : Job V K => revise x.1 x.2.1 x.2.2.1) := by
  let A := (Job V K × V) × V
  let x := input K A
  let w := x.first.first.last.first.twig d x.first.last
  let y := input K (A × Leaves V K)
  let a := y.first.first.first
  let i := y.first.first.last
  let j := y.first.last
  let g := a.last.first
  let b := a.last.last.first
  let t := a.first.atIdx d i
  let R := y.last.first
  let L := R.entry d d i j
  let p := ((g.root d i).index d i).branch
    (L.add ((b.row d t).mul (R.entry d d t j))) L
  let k := w.inspect (zero K _) p (zero K _)
  let r := (tab d (tab d k)).use .matrix
  refine (r.cap ?_).asFunction ?_
  · simp only [Atom.time]; nlinarith
  intro z
  ext i j
  change (match z.2.1.nodes (z.2.1.m i) with
    | .point => (0:K)
    | .pair T _ => if decide (z.2.1.m i = i) then
        T i j + z.2.2.1.row (z.1 i) * T (z.1 i) j else T i j
    | .fork _ _ _ _ => 0) = _
  simp only [revise,of_apply,decide_eq_true_eq]
  cases z.2.1.nodes (z.2.1.m i) <;> rfl

def many (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (160*(d.len+1)) (fun x : Job V K × V => decide (Many x.1.2.1 x.1.2.2.1 x.2)) := by
  let a := input K ((Job V K × V) × V)
  let x := a.first.first.last.first
  let p := a.first.first.last.last.first
  let h := a.first.last
  let i := a.last
  let g := ((p.group d i).index d h).conj (((x.root d i).index d (x.root d h)).negate)
  let k := existsAt d g
  refine (k.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro y
  apply Bool.eq_iff_iff.mpr
  simp [Many]

abbrev PendingRow (V K : Type) := Job V K × Matrix V V K

def enter (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (2048*(d.len+1)) (fun z : PendingRow V K × V =>
      let a := z.1.1
      let x := a.2.1
      let p := a.2.2.1
      let u := a.2.2.2
      match p.mode z.2 with
      | .off => x.nodes z.2
      | .pin => shorter u (x.nodes z.2)
      | .full => if Many x p z.2 then .fork u p.row x.toBed x.nodes
          else longer p.row u z.1.2 z.2 (x.nodes z.2)) := by
  let a := input K (PendingRow V K × V)
  let i := a.last
  let s := a.first.first
  let x := s.last.first
  let p := s.last.last.first
  let u := s.last.last.last
  let t := x.node d i
  let r := p.use .label
  let z := (s.pair i).seq (many d K)
  let b := (u.pair (r.pair (x.bed.pair x.nodes))).use .fork
  let g := (r.pair (u.pair (a.first.last.pair (i.pair t)))).seq (increase d K)
  let y := (u.pair t).seq (decrease V K)
  let m := p.mode d i
  let w := (m.use (.isKind .off)).branch t
    ((m.use (.isKind .pin)).branch y (z.branch b g))
  refine (w.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro z
  change (if decide (z.1.1.2.2.1.mode z.2 = .off) then z.1.1.2.1.nodes z.2 else
    if decide (z.1.1.2.2.1.mode z.2 = .pin) then shorter z.1.1.2.2.2 (z.1.1.2.1.nodes z.2)
    else if decide (Many z.1.1.2.1 z.1.1.2.2.1 z.2) then _ else _) = _
  cases e : z.1.1.2.2.1.mode z.2 <;> simp [e]

def records (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (4096*(d.len+1)^2) (fun x : Job V K =>
      replace x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let y := (reread d K).bind (tab d (enter d K))
  exact y.cap (by nlinarith)

end
end FastLDMI.Arbor.Code
