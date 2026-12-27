import Algorithm
import LACost

/-!
# Evaluating a pencil and building the array for a rank phase

The height estimates use only the original input, the cumulative point
and freshly computed numerical factorizations. A large expression used
twice is named by pairing it with the remaining state before composition.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.Algorithm

variable {F : Type} [Field F] [Height F] {r c n d g : ℕ}

def MBound {ι κ : Type} (H : ℕ) (A : Matrix ι κ F) : Prop := ∀ i j, ht (A i j) ≤ H
def VBound {ι : Type} (H : ℕ) (x : ι → F) : Prop := ∀ i, ht (x i) ≤ H

def InputBound (H : ℕ) (p : Input r c n F) : Prop :=
  MBound H p.1 ∧ ∀ i, MBound H (p.2 i)

def BlockBound (T : ℕ) (w : Blocks d r c n F) : Prop :=
  MBound T w.1 ∧ MBound T w.2

def evalHeight (n H X : ℕ) := H + n * (X+H+1) + 1

theorem eval_bound {p : Input r c n F} {x : Point n F} {H X : ℕ}
    (hp : InputBound H p) (hx : VBound X x) :
    MBound (evalHeight n H X) (atVal p x) := by
  intro i j
  rw [atVal,value,Matrix.add_apply,Matrix.sum_apply]
  have ht' (k : Fin n) : ht ((x k • p.2 k) i j) ≤ X+H :=
    (ht_mul _ _).trans (Nat.add_le_add (hx k) (hp.2 k i j))
  have hs := ht_sum ht'
  rw [Fintype.card_fin] at hs
  exact (ht_add _ _).trans (Nat.succ_le_succ (Nat.add_le_add (hp.1 i j) hs))

def evalCost (r c n H X : ℕ) :=
  let term := 7+17+X+H+1
  let total := (n+1)*(term+1+(X+H)+3)
  matrixTabCost r c 1 1 (11+total+H+n*(X+H+1)+1)

def certEval (H X : ℕ) :
    Cert F (fun q : Input r c n F × Point n F => InputBound H q.1 ∧ VBound X q.2)
      (fun q => atVal q.1 q.2) (evalCost r c n H X) := by
  let P (q : Input r c n F × Point n F) := InputBound H q.1 ∧ VBound X q.2
  let Y := (Input r c n F × Point n F) × Fin r × Fin c
  let Q (p : Y) := P p.1
  let term (p : Y) (i : Fin n) := p.1.2 i * p.1.1.2 i p.2.1 p.2.2
  let z := Cert.id (F := F) (P := fun a : Y × Fin n => Q a.1)
  let xi := z.fst.fst.snd.read z.snd
  let bi := (z.fst.fst.fst.snd.read z.snd).getM z.fst.snd.fst z.fst.snd.snd
  let m := xi.mul bi (fun a h => h.2 a.2) (fun a h => h.1.2 a.2 _ _)
  have small (p : Y) (h : Q p) (i : Fin n) : ht (term p i) ≤ X+H :=
    (ht_mul _ _).trans (Nat.add_le_add (h.2 i) (h.1.2 i _ _))
  let tot : Cert F Q (fun p => ∑ i, term p i)
      ((n+1)*(7+17+X+H+1+1+(X+H)+3)) :=
    (Cert.sum (P := Q) (f := term) m small).weaken (by rw [Fintype.card_fin]; exact le_rfl)
  let v := Cert.id (F := F) (P := Q)
  let a := v.fst.fst.fst.getM v.snd.fst v.snd.snd
  let entry := a.add tot (fun _ h => h.1.1 _ _) (s := H) (t := n*(X+H+1))
    (fun p h => by simpa only [Fintype.card_fin] using ht_sum (small p h))
  have all := Cert.mat (P := P) (f := fun q => atVal q.1 q.2) (entry.congr (by
    intro p _
    simp only [atVal,value,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,term]))
  exact all.weaken (by rw [Fintype.card_fin,Fintype.card_fin]; exact le_rfl)

/-- The two-dimensional specialization removes card and address notation. -/
def certSolve (d H : ℕ) :
    Cert F (fun M : Mat r c F => MBound H M) (LA.solve d)
      (LA.solveCost r c d 1 1 H) := by
  have z := LA.certSolve F (Fin r) (Fin c) d H
  exact z.weaken (by rw [Fintype.card_fin,Fintype.card_fin]; exact le_rfl)

def certRank (H : ℕ) :
    Cert F (fun M : Mat r c F => MBound H M) Matrix.rank (LA.solveCost r c 0 1 1 H + 1) :=
  (certSolve 0 H).fst.congr (fun M _ => LA.solve_rank 0 M)

theorem stack_bound {p : Input r c n F} {H : ℕ} (hp : InputBound H p) :
    BlockBound (LA.factorHeight r c H) (stack d p.2) := by
  constructor
  · intro i j
    simpa only [Fintype.card_fin] using LA.ht_solveU d (hp.2 j.1) i j.2
  · intro i j
    simpa only [Fintype.card_fin] using LA.ht_solveV d (hp.2 i.1) i.2 j

abbrev Solutions (d r c n : ℕ) (F : Type) := Fin n → LA.State (Fin r) (Fin c) F d

private def pack (u : Solutions d r c n F) : Blocks d r c n F :=
  (Matrix.of fun i j => (u j.1).U i j.2, Matrix.of fun i j => (u i.1).V i.2 j)

def packCost (d r c n : ℕ) :=
  matrixTabCost r (n*d) 1 3 18 + matrixTabCost (n*d) c 3 1 18 + 1

private def certPack :
    Cert F (fun _ : Solutions d r c n F => True) pack (packCost d r c n) := by
  let P (_ : Solutions d r c n F) := True
  let x := Cert.id (F := F) (P := fun z : Solutions d r c n F × Fin r × Row d n => P z.1)
  let y := Cert.id (F := F) (P := fun z : Solutions d r c n F × Row d n × Fin c => P z.1)
  let u := (x.fst.read x.snd.snd.fst).snd.snd.fst.getM x.snd.fst x.snd.snd.snd
  let v := (y.fst.read y.snd.fst.fst).snd.snd.snd.getM y.snd.fst.snd y.snd.snd
  have left := Cert.mat (P := P) (f := fun a => (pack a).1) u
  have right := Cert.mat (P := P) (f := fun a => (pack a).2) v
  exact (left.pair right).weaken (by
    simp only [Row,Fintype.card_prod,Fintype.card_fin]
    exact le_rfl)

def stackCost (d r c n H : ℕ) :=
  (n+1)*(5+LA.solveCost r c d 1 1 H+1+1+2) + packCost d r c n + 1

def certStack (d H : ℕ) :
    Cert F (fun B : Coeff r c n F => ∀ i, MBound H (B i)) (stack d) (stackCost d r c n H) := by
  let P (B : Coeff r c n F) := ∀ i, MBound H (B i)
  let z := Cert.id (F := F) (P := fun a : Coeff r c n F × Fin n => P a.1)
  let solve := (z.fst.read z.snd).thenDo (certSolve d H) (fun _ h => h _)
  have all := Cert.tab (P := P) (f := fun B i => LA.solve d (B i)) solve
  exact (all.thenDo certPack (fun _ _ => trivial)).weaken (by
    rw [Fintype.card_fin]
    exact le_rfl)

/-- The degree or logarithmic size of each entry of G U and of −V G U. -/
def guHeight (r c T H : ℕ) := r * (invHeight c H + T + 1)
def coreHeight (r c T H : ℕ) := c * (T + guHeight r c T H + 1)

private theorem ht_projector {M : Mat r c F} {H : ℕ} (h : MBound H M) :
    MBound (invHeight c H) (pivot M) := by
  intro j i
  simpa only [Fintype.card_fin] using LA.ht_solveG 0 h j i

private theorem ht_gu {w : Blocks d r c n F} {G : Mat c r F} {T H : ℕ}
    (hw : BlockBound T w) (hG : MBound (invHeight c H) G) :
    MBound (guHeight r c T H) (G * w.1) := by
  intro i j
  simpa only [Fintype.card_fin] using ht_mulM hG hw.1 i j

private theorem ht_vgu {w : Blocks d r c n F} {G : Mat c r F} {T H : ℕ}
    (hw : BlockBound T w) (hG : MBound (invHeight c H) G) :
    MBound (coreHeight r c T H) (w.2 * (G * w.1)) := by
  intro i j
  simpa only [Fintype.card_fin] using ht_mulM hw.2 (ht_gu hw hG) i j

theorem project_bound {w : Blocks d r c n F} {M : Mat r c F} {T H : ℕ}
    (hw : BlockBound T w) (hm : MBound H M) :
    VBound (coreHeight r c T H) (project w M).2 :=
  fun ij => ht_negM (ht_vgu hw (ht_projector hm)) ij.1 ij.2

def flattenCost (d n : ℕ) := (n*d*(n*d)+1)*18

private def certFlat : Cert F (fun _ : Block d n F => True) flatMat (flattenCost d n) := by
  let x := Cert.id (F := F) (P := fun _ : Block d n F × Entry d n => True)
  have h := Cert.tab (P := fun _ => True) (f := @flatMat d n F)
    (x.fst.getM x.snd.fst x.snd.snd)
  exact h.weaken (by simp only [Entry,Row,Fintype.card_prod,Fintype.card_fin]; exact le_rfl)

def coreCost (d r c n T H : ℕ) :=
  let gu := mmCost c r (n*d) 1 1 3 4 3 (invHeight c H) T
  let vgu := mmCost (n*d) c (n*d) 3 1 3 3 gu T (guHeight r c T H)
  let neg := negCost (n*d) (n*d) 3 3 vgu (coreHeight r c T H)
  3 + (neg+flattenCost d n+1) + 1

private abbrev CoreIn (d r c n : ℕ) (F : Type) :=
  Blocks d r c n F × LA.State (Fin r) (Fin c) F 0

private def certCore (T H : ℕ) :
    Cert F (fun q : CoreIn d r c n F =>
      BlockBound T q.1 ∧ MBound (invHeight c H) q.2.G)
      (fun q => (q.2.k,flatMat (-(q.1.2 * (q.2.G * q.1.1)))))
      (coreCost d r c n T H) := by
  let P (q : CoreIn d r c n F) := BlockBound T q.1 ∧ MBound (invHeight c H) q.2.G
  let x := Cert.id (F := F) (P := P)
  let gu := x.snd.snd.fst.mulM x.fst.fst (fun _ h => h.2) (fun _ h => h.1.1)
  let vgu := x.fst.snd.mulM gu (fun _ h => h.1.2) (fun _ h => ht_gu h.1 h.2)
  let neg := vgu.negM (fun _ h => ht_vgu h.1 h.2)
  have done := x.snd.fst.pair (neg.thenDo certFlat (fun _ _ => trivial))
  exact done.weaken (by simp only [Row,Fintype.card_prod,Fintype.card_fin]; exact le_rfl)

def projectCost (d r c n T H : ℕ) :=
  2+(2+LA.solveCost r c 0 1 1 H+1)+1 + coreCost d r c n T H + 1

def certProject (T H : ℕ) :
    Cert F (fun q : Blocks d r c n F × Mat r c F =>
      BlockBound T q.1 ∧ MBound H q.2) (fun q => project q.1 q.2)
      (projectCost d r c n T H) := by
  let x := Cert.id (F := F) (P := fun q : Blocks d r c n F × Mat r c F =>
    BlockBound T q.1 ∧ MBound H q.2)
  let t := x.snd.thenDo (certSolve 0 H) (fun _ h => h.2)
  let u := (x.fst.pair t).thenDo (certCore T H) (fun _ h => ⟨h.1,ht_projector h.2⟩)
  exact u.congr (fun _ _ => Prod.ext (LA.solve_rank _ _) rfl)

section Polynomial
variable {X : Type} {z D R C N H T : X → ℕ}

theorem poly_evalHeight (hn : PBound z N) (hh : PBound z H) (ht : PBound z T) :
    PBound z (fun u => evalHeight (N u) (H u) (T u)) :=
  (hh.add (hn.mul ((ht.add hh).add (.const 1)))).add (.const 1)

theorem poly_evalCost (hr : PBound z R) (hc : PBound z C) (hn : PBound z N)
    (hh : PBound z H) (ht : PBound z T) :
    PBound z (fun u => evalCost (R u) (C u) (N u) (H u) (T u)) := by
  have term := (((PBound.const 24).add ht).add hh).add (.const 1)
  have total := (hn.add (.const 1)).mul (((term.add (.const 1)).add (ht.add hh)).add (.const 3))
  exact pbound_matrixTabCost hr hc (.const 1) (.const 1)
    (((((PBound.const 11).add total).add hh).add
      (hn.mul ((ht.add hh).add (.const 1)))).add (.const 1))

theorem poly_stackCost (hd : PBound z D) (hr : PBound z R) (hc : PBound z C)
    (hn : PBound z N) (hh : PBound z H) :
    PBound z (fun u => stackCost (D u) (R u) (C u) (N u) (H u)) := by
  have sol := LA.poly_solveCost hr hc hd (.const 1) (.const 1) hh
  have pack := ((pbound_matrixTabCost hr (hn.mul hd) (.const 1) (.const 3) (.const 18)).add
    (pbound_matrixTabCost (hn.mul hd) hc (.const 3) (.const 1) (.const 18))).add (.const 1)
  have a := (hn.add (.const 1)).mul (((((PBound.const 5).add sol).add (.const 1)).add
    (.const 1)).add (.const 2))
  exact (a.add pack).add (.const 1)

theorem poly_guHeight (hr : PBound z R) (hc : PBound z C)
    (ht : PBound z T) (hh : PBound z H) :
    PBound z (fun u => guHeight (R u) (C u) (T u) (H u)) :=
  hr.mul (((pbound_invHeight hc hh).add ht).add (.const 1))

theorem poly_coreHeight (hr : PBound z R) (hc : PBound z C)
    (ht : PBound z T) (hh : PBound z H) :
    PBound z (fun u => coreHeight (R u) (C u) (T u) (H u)) :=
  hc.mul ((ht.add (poly_guHeight hr hc ht hh)).add (.const 1))

theorem poly_projectCost (hd : PBound z D) (hr : PBound z R) (hc : PBound z C)
    (hn : PBound z N) (ht : PBound z T) (hh : PBound z H) :
    PBound z (fun u => projectCost (D u) (R u) (C u) (N u) (T u) (H u)) := by
  let pc := fun m => PBound.const (s := z) m
  have w := hn.mul hd
  have gu := pbound_mmCost hc hr w (pc 1) (pc 1) (pc 3) (pc 4) (pc 3) (pbound_invHeight hc hh) ht
  have vgu := pbound_mmCost w hc w (pc 3) (pc 1) (pc 3) (pc 3) gu ht (poly_guHeight hr hc ht hh)
  have neg := pbound_negCost w w (pc 3) (pc 3) vgu (poly_coreHeight hr hc ht hh)
  have flat := ((w.mul w).add (pc 1)).mul (pc 18)
  have core := ((pc 3).add ((neg.add flat).add (pc 1))).add (pc 1)
  have sol := LA.poly_solveCost hr hc (pc 0) (pc 1) (pc 1) hh
  exact ((((pc 2).add (((pc 2).add sol).add (pc 1))).add (pc 1)).add core).add (pc 1)

end Polynomial
end BoundedRank.Algorithm
