import BDProbe
import BDMinors
import LACost

/-!
# A costed regularity test and center update

For `X = drive d z` and `C = square D`, one elimination of the gate
`1 - X * C` provides both its rank and, on the full-rank branch, its inverse.
The identity `Reg.changed` computes the new center by multiplying C by that
inverse. There is no determinant instruction.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank
open scoped Classical

section Costs

def gateHeight (H G : ℕ) := 0 + (G + H) + 1

def probeHeight (d n H G : ℕ) := n*d * (H + invHeight (n*d) (gateHeight H G) + 1)

private def gateCost (r H G : ℕ) :=
  let scaled := matrixTabCost r r 3 3 (8+6+G+H+1)
  subCost r r 3 3 (eyeCost r 3) scaled 0 (G + H)

private def outputCost (r H G : ℕ) :=
  let j := invHeight r (gateHeight H G)
  let dot := (r+1) * (13 + 13 + H + j + 1 + 3 + (H+j) + 3)
  (r*r+1) * (dot + 7 + 2)

private def finishCost (r H G : ℕ) := 3 + (r+1) + 1 + (outputCost r H G + 1) + 1 + 1

def probeCost (d n H G : ℕ) :=
  let r := n*d
  let solve := gateCost r H G + LA.solveCost r r 0 3 3 (gateHeight H G) + 1
  1 + solve + 1 + finishCost r H G + 1

end Costs

section Polynomial
variable {X : Type} {s d n H G : X → ℕ}

theorem pbound_gateHeight (hH : PBound s H) (hG : PBound s G) :
    PBound s (fun x => gateHeight (H x) (G x)) :=
  ((PBound.const 0).add (hG.add hH)).add (.const 1)

theorem pbound_probeHeight (hd : PBound s d) (hn : PBound s n)
    (hH : PBound s H) (hG : PBound s G) :
    PBound s (fun x => probeHeight (d x) (n x) (H x) (G x)) := by
  have r := hn.mul hd
  exact r.mul ((hH.add (pbound_invHeight r (pbound_gateHeight hH hG))).add (.const 1))

theorem pbound_probeCost (hd : PBound s d) (hn : PBound s n)
    (hH : PBound s H) (hG : PBound s G) :
    PBound s (fun x => probeCost (d x) (n x) (H x) (G x)) := by
  let pc := fun y => PBound.const (s := s) y
  have r := hn.mul hd
  have gh := pbound_gateHeight hH hG
  have scaled := pbound_matrixTabCost r r (pc 3) (pc 3) ((((pc 14).add hG).add hH).add (pc 1))
  have gate := pbound_subCost r r (pc 3) (pc 3) (pbound_eyeCost r (pc 3)) scaled
    (pc 0) (hG.add hH)
  have hi := pbound_invHeight r gh
  have elem := (((pc 26).add hH).add hi).add (pc 1)
  have dot := (r.add (pc 1)).mul (((elem.add (pc 3)).add (hH.add hi)).add (pc 3))
  have out := ((r.mul r).add (pc 1)).mul ((dot.add (pc 7)).add (pc 2))
  have cmp := ((pc 3).add (r.add (pc 1))).add (pc 1)
  have fin := ((cmp.add (out.add (pc 1))).add (pc 1)).add (pc 1)
  have sol := (gate.add (LA.poly_solveCost r r (pc 0) (pc 3) (pc 3) gh)).add (pc 1)
  exact ((((pc 1).add sol).add (pc 1)).add fin).add (pc 1)

end Polynomial

variable {d n H G : ℕ} {F : Type} [Field F] [Height F]
    {D D' : Data d n F} {z : Point n F}

theorem ht_gate (hD : ∀ e, ht (D e) ≤ H) (hz : ∀ i, ht (z i) ≤ G) (i j : Row d n) :
    ht (gate D z i j) ≤ gateHeight H G := by
  rw [gate, drive, Matrix.sub_apply, Matrix.diagonal_mul]
  exact (ht_sub _ _).trans (Nat.succ_le_succ (Nat.add_le_add (ht_oneM _ _)
    ((ht_mul _ _).trans (Nat.add_le_add (hz i.1) (hD (i,j))))))

theorem ht_probe (hD : ∀ e, ht (D e) ≤ H) (hz : ∀ i, ht (z i) ≤ G)
    (h : probe D z = some D') (e : Entry d n) : ht (D' e) ≤ probeHeight d n H G := by
  obtain ⟨ok,rfl⟩ := probe_eq_some.mp h
  change ht (square (change D z) e.1 e.2) ≤ _
  rw [ok.changed]
  have hC : ∀ i j, ht (square D i j) ≤ H := fun i j => hD (i,j)
  have hi := ht_invMatrix (ht_gate hD hz)
  simpa only [probeHeight, Row, Fintype.card_prod, Fintype.card_fin] using
    ht_mulM hC hi e.1 e.2

namespace Probe

abbrev Input (d n : ℕ) (F : Type) := Data d n F × Point n F
abbrev Result (d n : ℕ) (F : Type) := Input d n F × LA.State (Row d n) (Row d n) F 0

def SmallInput (H G : ℕ) (p : Input d n F) :=
  (∀ e, ht (p.1 e) ≤ H) ∧ ∀ i, ht (p.2 i) ≤ G

def SmallResult (H G : ℕ) (q : Result d n F) :=
  (∀ e, ht (q.1.1 e) ≤ H) ∧
  ∀ i j, ht (q.2.G i j) ≤ invHeight (n*d) (gateHeight H G)

def certGate :
    Cert F (fun p : Input d n F => SmallInput H G p)
      (fun p => gate p.1 p.2) (gateCost (n*d) H G) := by
  let Q := fun p : Input d n F => SmallInput H G p
  let x := Cert.id (F := F) (P := fun p : Input d n F × Entry d n => Q p.1)
  let v := x.fst.snd.read x.snd.fst.fst
  let a := x.fst.fst.read x.snd
  let t := v.mul a (fun p h => h.2 p.2.1.1) (fun p h => h.1 p.2)
  let f := fun p : Input d n F => drive d p.2 * square p.1
  have height : ∀ p, Q p → ∀ i j, ht (f p i j) ≤ G + H := by
    intro p h i j
    unfold f
    rw [drive, Matrix.diagonal_mul]
    exact (ht_mul _ _).trans (Nat.add_le_add (h.2 i.1) (h.1 (i,j)))
  let c := Cert.mat (P := Q) (f := f) (t.congr (by
    intro p _
    dsimp only [f,drive]
    rw [Matrix.diagonal_mul]
    rfl))
  let b := (Cert.oneM (Row d n)).subM c (fun _ _ => ht_oneM) height
  have card : Fintype.card (Row d n) = n*d := by simp [Row]
  exact b.weaken (by rw [card]; exact le_rfl)

def finish (q : Result d n F) : Option (Data d n F) :=
  if decide (q.2.k = n*d) then some (flatMat (square q.1.1 * q.2.G)) else none

omit [Height F] in
theorem finish_eq (D : Data d n F) (z : Point n F) :
    finish ((D,z), LA.solve 0 (gate D z)) = probe D z := by
  have eq : (LA.solve 0 (gate D z)).k = n*d ↔ Reg D z := by
    rw [LA.solve_rank]
    simpa only [Reg, Row, Fintype.card_prod, Fintype.card_fin] using rankDet (gate D z)
  by_cases ok : Reg D z
  · have kh := eq.mpr ok
    simp [finish, probe, kh, ok, LA.solve_inv 0 (A := gate D z) ok, ← ok.changed]
  · have kh := mt eq.mp ok
    simp [finish, probe, kh, ok]

def certOutput : Cert F (fun q : Result d n F => SmallResult H G q)
    (fun q => flatMat (square q.1.1 * q.2.G)) (outputCost (n*d) H G) := by
  let Q := fun q : Result d n F => SmallResult H G q
  let R := fun p : Result d n F × Entry d n => Q p.1
  let term (p : Result d n F × Entry d n) (j : Row d n) :=
    p.1.1.1 (p.2.1,j) * p.1.2.G j p.2.2
  let x := Cert.id (F := F) (P := fun v : (Result d n F × Entry d n) × Row d n => R v.1)
  let c := x.fst.fst.fst.fst.read (x.fst.snd.fst.pair x.snd)
  let b := x.fst.fst.snd.snd.fst.getM x.snd x.fst.snd.snd
  let prod := c.mul b (fun _ h => h.1 _) (fun _ h => h.2 _ _)
  let each := Cert.sum (P := R) (f := term) prod (fun p h j =>
    (ht_mul _ _).trans (Nat.add_le_add (h.1 (p.2.1,j)) (h.2 j p.2.2)))
  let out := Cert.tab (P := Q) (f := fun q => flatMat (square q.1.1 * q.2.G)) each
  have cr : Fintype.card (Row d n) = n*d := by simp [Row]
  have ce : Fintype.card (Entry d n) = n*d*(n*d) := by simp [Entry, Row]
  exact out.weaken (by rw [ce, cr]; exact le_rfl)

def certFinish : Cert F (fun q : Result d n F => SmallResult H G q)
    finish (finishCost (n*d) H G) := by
  let t := Cert.id (F := F) (P := fun q : Result d n F => SmallResult H G q)
  let full := t.snd.fst.eqN (Cert.num (n*d))
  exact full.branch (certOutput.some.restrict (fun _ h => h.1)) Cert.none

end Probe

def certProbe : Cert F
    (fun q : Data d n F × Point n F => (∀ e, ht (q.1 e) ≤ H) ∧ ∀ i, ht (q.2 i) ≤ G)
    (fun q => probe q.1 q.2) (probeCost d n H G) := by
  let q := fun p : Probe.Input d n F => Probe.SmallInput H G p
  let x := Cert.id (F := F) (P := q)
  let c := Probe.certGate (d := d) (n := n) (F := F) (H := H) (G := G)
  have card : Fintype.card (Row d n) = n*d := by simp [Row]
  let lin := (LA.certSolve F (Row d n) (Row d n) 0 (gateHeight H G)).weaken
    (b := LA.solveCost (n*d) (n*d) 0 3 3 (gateHeight H G)) (by rw [card]; exact le_rfl)
  let s := c.thenDo lin (fun _ h => ht_gate h.1 h.2)
  let b := (x.pair s).thenDo (Probe.certFinish (F := F) (d := d) (n := n) (H := H) (G := G)) (by
    intro p h
    refine ⟨h.1,?_⟩
    have hi := LA.ht_solveG 0 (ht_gate h.1 h.2)
    rw [card] at hi
    exact hi)
  exact b.congr (fun p _ => Probe.finish_eq _ _)

end BoundedRank
