import PfaffianRecognition.ControlCost
import AlgorithmData
import PITDetCost

/-!
# Compiling the Tutte matrix and its fixed rank-two factors
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Cost
open BoundedRank BoundedRank.Algorithm

variable {F : Type} [Field F] [Height F] {n m X : ℕ} {x : Point m F}

theorem input_bound (G : Graph n m) : InputBound 0 (input G : Input n n m F) := by
  constructor
  · intro i j
    simp [input]
  · intro e i j
    simp only [input,edge,Matrix.of_apply]
    split <;> simp

theorem blocks_bound (G : Graph n m) : BlockBound 0 (blocks G : Blocks 2 n n m F) := by
  constructor <;> intro i j <;>
    simp only [blocks,cols,rows,Matrix.of_apply] <;> split <;> simp

theorem erase_bound (h : VBound X x) (e : Fin m) : VBound X (erase e x) := by
  intro i
  unfold erase
  split
  · simp
  · exact h i

theorem force_bound (h : VBound X x) (G : Graph n m) (e : Fin m) :
    VBound X (force G e x) := by
  intro i
  unfold force
  split
  · simp
  · exact h i

def inputCost (n m : ℕ) := (n*n+1)*6 + (m+1)*((n*n+1)*85+3) + 1

def blocksCost (n m : ℕ) := (n*(m*2)+1)*67 + (m*2*n+1)*67 + 1

def certEdge :
    Cert F (fun _ : (Graph n m × Fin m) × Fin n × Fin n => True)
      (fun p => edge p.1.1 p.1.2 p.2.1 p.2.2 : _ → F) 80 := by
  let z := Cert.id (F := F) (P := fun _ : (Graph n m × Fin m) × Fin n × Fin n => True)
  let e := z.fst.fst.read z.fst.snd
  let a := e.eqI (z.snd.fst.pair z.snd.snd)
  let b := e.eqI (z.snd.snd.pair z.snd.fst)
  exact (chooseIf (either a b) Cert.one Cert.zero).weaken (by
    simp only [Index.width_prod,Index.width_fin]; decide)

def certInput :
    Cert F (fun _ : Graph n m => True) (input (F := F)) (inputCost n m) := by
  let a := Cert.mat (F := F) (P := fun _ : Graph n m => True)
    (f := fun _ => (0 : Mat n n F)) Cert.zero
  let b := Cert.mat (F := F) (P := fun _ : Graph n m × Fin m => True)
    (f := fun p => (edge p.1 p.2 : Mat n n F)) certEdge
  let c := Cert.tab (P := fun _ : Graph n m => True) (f := edge) b
  exact (a.pair c).weaken (by
    simp only [Fintype.card_fin,Index.width_prod,Index.width_fin,inputCost]; exact le_rfl)

def certLeft :
    Cert F (fun _ : Graph n m × Fin n × Row 2 m => True)
      (fun p => (blocks (F := F) p.1).1 p.2.1 p.2.2) 60 := by
  let z := Cert.id (F := F) (P := fun _ : Graph n m × Fin n × Row 2 m => True)
  let e := z.fst.read z.snd.snd.fst
  let a := chooseIf (z.snd.snd.snd.eqI (Cert.fin 0)) e.fst e.snd
  exact (chooseIf (a.eqI z.snd.fst) Cert.one Cert.zero).weaken (by
    simp only [Index.width_fin]; decide)

def certRight :
    Cert F (fun _ : Graph n m × Row 2 m × Fin n => True)
      (fun p => (blocks (F := F) p.1).2 p.2.1 p.2.2) 60 := by
  let z := Cert.id (F := F) (P := fun _ : Graph n m × Row 2 m × Fin n => True)
  let e := z.fst.read z.snd.fst.fst
  let a := chooseIf (z.snd.fst.snd.eqI (Cert.fin 0)) e.snd e.fst
  exact (chooseIf (a.eqI z.snd.snd) Cert.one Cert.zero).weaken (by
    simp only [Index.width_fin]; decide)

def certBlocks :
    Cert F (fun _ : Graph n m => True) (blocks (F := F)) (blocksCost n m) := by
  let a := Cert.mat (P := fun _ : Graph n m => True)
    (f := fun G => (blocks (F := F) G).1) certLeft
  let b := Cert.mat (P := fun _ : Graph n m => True)
    (f := fun G => (blocks (F := F) G).2) certRight
  exact (a.pair b).weaken (by
    simp only [Row,Fintype.card_prod,Fintype.card_fin,Index.width_prod,Index.width_fin,
      blocksCost]; exact le_rfl)

def eraseCost (m : ℕ) := (m+1)*23

def certErase :
    Cert F (fun _ : Fin m × Point m F => True) (fun p => erase p.1 p.2) (eraseCost m) := by
  let z := Cert.id (F := F) (P := fun _ : (Fin m × Point m F) × Fin m => True)
  let b := chooseIf (z.snd.eqI z.fst.fst) Cert.zero (z.fst.snd.read z.snd)
  let t := Cert.tab (P := fun _ : Fin m × Point m F => True) (f := fun p => erase p.1 p.2)
    (b.weaken (b := 20) (by simp only [Index.width_fin]; decide))
  exact t.weaken (by rw [Fintype.card_fin]; exact le_rfl)

def tutteCost (n m X : ℕ) := (2+inputCost n m+1)+2+1+evalCost n n m 0 X+1

def certTutte (X : ℕ) :
    Cert F (fun q : Graph n m × Point m F => VBound X q.2)
      (fun q => tutte q.1 q.2) (tutteCost n m X) := by
  let z := Cert.id (F := F) (P := fun q : Graph n m × Point m F => VBound X q.2)
  let a := z.fst.thenDo certInput (fun _ _ => trivial)
  exact (a.pair z.snd).thenDo (certEval 0 X) fun _ h => ⟨input_bound _,h⟩

def detHeight (n m X : ℕ) := (n+1)^3 * (evalHeight m 0 X+1)

def detCost (n m X : ℕ) := tutteCost n m X + PIT.Det.detCost n (evalHeight m 0 X) + 1

theorem det_bound (G : Graph n m) (h : VBound X x) :
    ht (tutte G x).det ≤ detHeight n m X := by
  simpa only [Fintype.card_fin,detHeight] using ht_det (eval_bound (input_bound G) h)

def certDet (X : ℕ) :
    Cert F (fun q : Graph n m × Point m F => VBound X q.2)
      (fun q => (tutte q.1 q.2).det) (detCost n m X) :=
  (certTutte X).thenDo (PIT.Det.certDet (evalHeight m 0 X))
    (fun _ h => eval_bound (input_bound _) h)

end Pfaffian.Cost
