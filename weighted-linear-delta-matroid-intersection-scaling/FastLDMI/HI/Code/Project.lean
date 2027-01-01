import FastLDMI.HI.Code.Freeze

/-! # Keeping split pairs and restricting the cut masks -/
set_option maxHeartbeats 900000
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "N" => size T I R
local notation "F" => Frozen T I R K
local notation "E" => Finset W × ℕ
local notation "J" => F × Mat W K × Finset R

def retain : Plan z K (fun f : F => f.keep)
    (fun f => 200*N*(1+f.cuts.length)) := by
  let f := Cell.left z K F R
  let j := Cell.right z K F R
  let used := (f.use .frozenUsed).has j .reserve
  let cuts := (f.use .frozenCuts).plan
  let e := Cell.right z K (F × R) (E)
  let inside := e.fst.hasV (j.asTip.first (E))
  let outside := (e.fst.hasV (j.asBud.first (E))).not
  let test := used.plan.binary (cuts.any (inside.and outside)) .both
  apply (Plan.bits .reserve test).fit
  · intro x
    ext j
    simp [Frozen.keep,HI.tip,HI.bud]
  intro x
  have len : z.reserve.indices.length < N := by
    change z.reserve.len < N
    rw [Axis.length_eq]
    exact size.reserve
  simp only [Lane.axis,visit_const,Atom.ticks]
  have := Nat.mul_le_mul_right x.cuts.length len.le
  rw [mul_comm N x.cuts.length] at this
  ring_nf
  omega

def remains : Cell z K (fun x : Finset R × W => x.2 ∈ slots univ univ x.1) 100 := by
  let a := Cell.left z K (Finset R) W
  let x := Cell.right z K (Finset R) W
  let y := Cell.right z K ((Finset R) × W) ((I ⊕ R) ⊕ (I ⊕ R))
  let i := Cell.right z K ((Finset R × W) × ((I ⊕ R) ⊕ (I ⊕ R))) (I ⊕ R)
  let j := Cell.right z K (((Finset R × W) × ((I ⊕ R) ⊕ (I ⊕ R))) × (I ⊕ R)) R
  let aux := (((a.first ((I ⊕ R) ⊕ (I ⊕ R))).first (I ⊕ R)).first R).has j .reserve
  let side := i.cases (.op .truth) aux
  let out := x.cases (.op .truth) (y.cases side side)
  apply (out.cap (m := 100) (of_decide_eq_true rfl)).cast
  rintro ⟨_,_|((_|_)|(_|_))⟩ <;> simp [slots]

def restrict : Plan z K (fun p : (J) × (E) => trimEdge p.1.2.2 p.2)
    (fun _ => 200*N) := by
  let q := Cell.input z K ((J) × (E))
  let x := Cell.right z K ((J) × (E)) W
  let test := ((q.fst.snd.snd.first W).pair x).seq (remains z K)
  let bit := ((q.snd.fst.first W).hasV x).and test
  let mask := Plan.mask .vertex bit
  apply (mask.pair q.snd.snd.plan).fit
  · intro x
    simp only [trimEdge,id_eq]
    congr 1
    ext i
    simp
  intro x
  simp only [Atom.ticks,Lane.axis,axis_len,size]
  omega

def project : Plan z K (fun p : J => p.1.project p.2.1 p.2.2)
    (fun p => 400*N*(1+p.1.cuts.length)) := by
  let p := Cell.input z K (J)
  let c := (p.fst.use .frozenCuts).plan.listMap (restrict z K)
  let result := p.snd.fst.plan.pair (p.snd.snd.plan.pair (c.pair (p.fst.use .frozenP).plan))
  apply (result.use .makeFrozen).cap
  intro x
  have pos : 0 < N := size.pos
  have := Nat.le_mul_of_pos_right x.1.cuts.length pos
  simp only [Atom.ticks,visit_const,id_eq]
  ring_nf
  omega

end FastLDMI.HI.Code
