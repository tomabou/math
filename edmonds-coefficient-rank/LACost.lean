import LASize

/-!
# Elementary operation certificates for rectangular linear algebra

A pass constructs the residual and both complementary projections by
matrix multiplication and subtraction. It scans the residual and, at a
nonzero pivot, fills three new arrays. The formulas below are the bounds
of these compositional certificates. In particular `solveCost` accounts
for every pass including passes after the last pivot.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.LA
open scoped Classical
open Matrix

section Costs

def prepareCost (m n wm wn H : ℕ) :=
  let i := invHeight n H
  let mg := mmCost m n m wm wn wm 2 4 H i
  let gm := mmCost n m n wn wm wn 4 2 i H
  let mgm := mmCost m m n wm wm wn mg 2 (mgHeight n H) H
  let r := subCost m n wm wn 2 mgm H (m * (mgHeight n H + H + 1))
  let c := subCost n n wn wn (eyeCost n wn) gm 0 (gmHeight m n H)
  let e := subCost m m wm wm (eyeCost m wm) mg 0 (mgHeight n H)
  2 + (r + (c + e + 1) + 1) + 1

def seekCost (m n wm wn H : ℕ) :=
  (m * n + 1) * (11 + residualHeight m n H + 1 + 1 + 3 + 1 + (wm + wn + 1) + 2)

def gCost (m n wm wn H : ℕ) :=
  let r := residualHeight m n H
  let c := 0 + gmHeight m n H + 1
  let e := 0 + mgHeight n H + 1
  let left := 14 + (14 + r + 1) + c + r + 1
  let outer := left + 14 + (c + r) + e + 1
  let entry := 13 + outer + invHeight n H + (c + r + e) + 1
  (n * m + 1) * (entry + (wn + wm + 1) + 2)

def uCost (m d wm : ℕ) :=
  (m * d + 1) * (38 + (wm + 1 + 1) + 2)

def vCost (m n d wn H : ℕ) :=
  let r := residualHeight m n H
  let row := (14 + r + 1) + 13 + r + r + 1
  (d * n + 1) * (10 + row + 14 + 1 + (1 + wn + 1) + 2)

def nextCost (m n d wm wn H : ℕ) :=
  let uv := uCost m d wm + vCost m n d wn H + 1
  let st := 7 + (gCost m n wm wn H + uv + 1) + 1
  seekCost m n wm wn H + 2 + st + 1

def solveCost (m n d wm wn H : ℕ) :=
  let uv := zeroCost m d wm 1 + zeroCost d n 1 wn + 1
  let init := 1 + (zeroCost n m wn wm + uv + 1) + 1
  let body := prepareCost m n wm wn H + nextCost m n d wm wn H + 1
  init + (n + 1) * (body + 2)

end Costs

section Bounds

variable {X : Type} {size m n d wm wn H : X → ℕ}

theorem poly_factorHeight (hm : PBound size m) (hn : PBound size n) (hH : PBound size H) :
    PBound size (fun x => factorHeight (m x) (n x) (H x)) := by
  have mg := hn.mul ((hH.add (pbound_invHeight hn hH)).add (PBound.const 1))
  have r := (hH.add (hm.mul ((mg.add hH).add (PBound.const 1)))).add (PBound.const 1)
  exact r.add r

theorem poly_solveCost (hm : PBound size m) (hn : PBound size n) (hd : PBound size d)
    (hwm : PBound size wm) (hwn : PBound size wn) (hH : PBound size H) :
    PBound size (fun x => solveCost (m x) (n x) (d x) (wm x) (wn x) (H x)) := by
  let pc := fun t => PBound.const (s := size) t
  have hi := pbound_invHeight hn hH
  have hmg := hn.mul ((hH.add hi).add (pc 1))
  have hgm := hm.mul ((hi.add hH).add (pc 1))
  have hmgm := hm.mul ((hmg.add hH).add (pc 1))
  have r := (hH.add hmgm).add (pc 1)
  have c := ((pc 0).add hgm).add (pc 1)
  have e := ((pc 0).add hmg).add (pc 1)
  have prep : PBound size (fun x => prepareCost (m x) (n x) (wm x) (wn x) (H x)) := by
    have mg := pbound_mmCost hm hn hm hwm hwn hwm (pc 2) (pc 4) hH hi
    have gm := pbound_mmCost hn hm hn hwn hwm hwn (pc 4) (pc 2) hi hH
    have mgm := pbound_mmCost hm hm hn hwm hwm hwn mg (pc 2) hmg hH
    have res := pbound_subCost hm hn hwm hwn (pc 2) mgm hH hmgm
    have col := pbound_subCost hn hn hwn hwn (pbound_eyeCost hn hwn) gm (pc 0) hgm
    have row := pbound_subCost hm hm hwm hwm (pbound_eyeCost hm hwm) mg (pc 0) hmg
    exact ((pc 2).add ((res.add ((col.add row).add (pc 1))).add (pc 1))).add (pc 1)
  have seek : PBound size (fun x => seekCost (m x) (n x) (wm x) (wn x) (H x)) := by
    have k := (((((pc 11).add r).add (pc 1)).add (pc 1)).add (pc 3)).add (pc 1)
    exact ((hm.mul hn).add (pc 1)).mul ((k.add ((hwm.add hwn).add (pc 1))).add (pc 2))
  have g : PBound size (fun x => gCost (m x) (n x) (wm x) (wn x) (H x)) := by
    have left := ((((pc 14).add (((pc 14).add r).add (pc 1))).add c).add r).add (pc 1)
    have outer := (((left.add (pc 14)).add (c.add r)).add e).add (pc 1)
    have entry := ((((pc 13).add outer).add hi).add ((c.add r).add e)).add (pc 1)
    exact ((hn.mul hm).add (pc 1)).mul ((entry.add ((hwn.add hwm).add (pc 1))).add (pc 2))
  have u : PBound size (fun x => uCost (m x) (d x) (wm x)) :=
    ((hm.mul hd).add (pc 1)).mul (((pc 38).add ((hwm.add (pc 1)).add (pc 1))).add (pc 2))
  have v : PBound size (fun x => vCost (m x) (n x) (d x) (wn x) (H x)) := by
    have row := ((((((pc 14).add r).add (pc 1)).add (pc 13)).add r).add r).add (pc 1)
    have k := (((pc 10).add row).add (pc 14)).add (pc 1)
    exact ((hd.mul hn).add (pc 1)).mul ((k.add (((pc 1).add hwn).add (pc 1))).add (pc 2))
  have st := ((pc 7).add ((g.add ((u.add v).add (pc 1))).add (pc 1))).add (pc 1)
  have body := (prep.add (((seek.add (pc 2)).add st).add (pc 1))).add (pc 1)
  have uv := ((pbound_zeroCost hm hd hwm (pc 1)).add
    (pbound_zeroCost hd hn (pc 1) hwn)).add (pc 1)
  have init := ((pc 1).add (((pbound_zeroCost hn hm hwn hwm).add uv).add (pc 1))).add (pc 1)
  exact init.add ((hn.add (pc 1)).mul (body.add (pc 2)))

end Bounds

variable {m n F : Type} [Field F] [Height F] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n] {d H : ℕ}

private abbrev Work (m n F : Type) (d : ℕ) :=
  State m n F d × Matrix m n F × Matrix n n F × Matrix m m F

private def prepare (M : Matrix m n F) (s : State m n F d) : Work m n F d :=
  (s, residual M s.G, 1 - s.G * M, 1 - M * s.G)

private def Valid (H : ℕ) (p : Matrix m n F × State m n F d) :=
  (∀ a b, ht (p.1 a b) ≤ H) ∧ Good p.1 p.2

local notation "nr" => Fintype.card m
local notation "nc" => Fintype.card n

private structure Ready (H : ℕ) (x : Work m n F d) : Prop where
  G : ∀ b a, ht (x.1.G b a) ≤ invHeight nc H
  R : ∀ a b, ht (x.2.1 a b) ≤ residualHeight nr nc H
  C : ∀ b j, ht (x.2.2.1 b j) ≤ 0 + gmHeight nr nc H + 1
  E : ∀ i a, ht (x.2.2.2 i a) ≤ 0 + mgHeight nc H + 1

private theorem prepared (p : Matrix m n F × State m n F d) (h : Valid H p) :
    Ready H (prepare p.1 p.2) := by
  refine ⟨h.2.ht_G h.1, h.2.ht_R h.1, ?_, ?_⟩
  · intro b j
    change ht (((1 : Matrix n n F) - p.2.G * p.1) b j) ≤ _
    rw [sub_apply]
    exact (ht_sub _ _).trans (Nat.succ_le_succ
      (Nat.add_le_add (ht_oneM _ _) (h.2.ht_GM h.1 _ _)))
  · intro i a
    change ht (((1 : Matrix m m F) - p.1 * p.2.G) i a) ≤ _
    rw [sub_apply]
    exact (ht_sub _ _).trans (Nat.succ_le_succ
      (Nat.add_le_add (ht_oneM _ _) (h.2.ht_MG h.1 _ _)))

variable [Index m] [Index n]
local notation "wr" => Index.width m
local notation "wc" => Index.width n

private def certPrepare :
    Cert F (fun p : Matrix m n F × State m n F d => Valid H p)
      (fun p => prepare p.1 p.2) (prepareCost nr nc wr wc H) := by
  let input := Cert.id (F := F) (P := fun p : Matrix m n F × State m n F d => Valid H p)
  let A := input.fst
  let B := input.snd.snd.fst
  let mg := A.mulM B (fun p h => h.1) (fun p h => h.2.ht_G h.1)
  let gm := B.mulM A (fun p h => h.2.ht_G h.1) (fun p h => h.1)
  let mgm := mg.mulM A (fun p h => h.2.ht_MG h.1) (fun p h => h.1)
  let r := A.subM mgm (fun p h => h.1) (fun p h => ht_mulM (h.2.ht_MG h.1) h.1)
  let c := (Cert.oneM n).subM gm (fun _ _ => ht_oneM) (fun p h => h.2.ht_GM h.1)
  let e := (Cert.oneM m).subM mg (fun _ _ => ht_oneM) (fun p h => h.2.ht_MG h.1)
  exact input.snd.pair (r.pair (c.pair e))

private def certSeek :
    Cert F (fun x : Work m n F d => Ready H x)
      (fun x => seek x.2.1) (seekCost nr nc wr wc H) := by
  let a := Cert.id (F := F) (P := fun p : Work m n F d × (m × n) => Ready H p.1)
  let b := (a.fst.snd.fst.getM a.snd.fst a.snd.snd).isZero (fun p h => h.R p.2.1 p.2.2)
  let c := b.branch (Cert.none (Y := m × n)) (a.snd.some.restrict (fun _ h => h.1))
  exact (Cert.scan (P := fun x : Work m n F d => Ready H x)
    (f := fun x => test x.2.1) c).weaken (by rw [Fintype.card_prod]; exact le_rfl)

private abbrev PivotInput (m n F : Type) (d : ℕ) := Work m n F d × (m × n)

private def freshG (x : PivotInput m n F d) : Matrix n m F :=
  of fun b a => x.1.1.G b a + x.1.2.2.1 b x.2.2 *
    (x.1.2.1 x.2.1 x.2.2)⁻¹ * x.1.2.2.2 x.2.1 a

private def freshU (x : PivotInput m n F d) : Matrix m (Fin d) F :=
  of fun a q => if q.val = x.1.1.k then x.1.2.1 a x.2.2 else x.1.1.U a q

private def freshV (x : PivotInput m n F d) : Matrix (Fin d) n F :=
  of fun q b => if q.val = x.1.1.k then
    (x.1.2.1 x.2.1 x.2.2)⁻¹ * x.1.2.1 x.2.1 b else x.1.1.V q b

omit [Index m] [Index n] [DecidableEq m] [DecidableEq n] in
private theorem Ready.ht_p {x : Work m n F d} (h : Ready H x) (i : m) (j : n) :
    ht ((x.2.1 i j)⁻¹) ≤ residualHeight nr nc H :=
  (ht_inv _).trans (h.R i j)

omit [Index m] [Index n] [DecidableEq m] [DecidableEq n] in
private theorem Ready.ht_left {x : Work m n F d} (h : Ready H x) (i : m) (j b : n) :
    ht (x.2.2.1 b j * (x.2.1 i j)⁻¹) ≤
      0 + gmHeight nr nc H + 1 + residualHeight nr nc H :=
  (ht_mul _ _).trans (Nat.add_le_add (h.C b j) (h.ht_p i j))

private def certG : Cert F (fun x : PivotInput m n F d => Ready H x.1)
    freshG (gCost nr nc wr wc H) := by
  let t := Cert.id (F := F) (P := fun p : PivotInput m n F d × (n × m) => Ready H p.1.1)
  let g := t.fst.fst.fst.snd.fst.getM t.snd.fst t.snd.snd
  let c := t.fst.fst.snd.snd.fst.getM t.snd.fst t.fst.snd.snd
  let e := t.fst.fst.snd.snd.snd.getM t.fst.snd.fst t.snd.snd
  let r := t.fst.fst.snd.fst.getM t.fst.snd.fst t.fst.snd.snd
  let p := r.inv (fun _ h => h.R _ _)
  let l := c.mul p (fun _ h => h.C _ _) (fun _ h => h.ht_p _ _)
  let o := l.mul e (fun _ h => h.ht_left _ _ _) (fun _ h => h.E _ _)
  let a := g.add o (fun _ h => h.G _ _) (fun _ h => (ht_mul _ _).trans
    (Nat.add_le_add (h.ht_left _ _ _) (h.E _ _)))
  exact Cert.mat (P := fun x : PivotInput m n F d => Ready H x.1) (f := freshG) a

private def certU : Cert F (fun x : PivotInput m n F d => Ready H x.1)
    freshU (uCost nr d wr) := by
  let t := Cert.id (F := F) (P := fun p : PivotInput m n F d × (m × Fin d) => Ready H p.1.1)
  let hit := t.snd.snd.val.eqN t.fst.fst.fst.fst
  let u := t.fst.fst.fst.snd.snd.fst.getM t.snd.fst t.snd.snd
  let r := t.fst.fst.snd.fst.getM t.snd.fst t.fst.snd.snd
  let a := hit.branch (r.restrict (fun _ h => h.1)) (u.restrict (fun _ h => h.1))
  exact (Cert.mat (P := fun x : PivotInput m n F d => Ready H x.1) (f := freshU)
    (a.congr (fun _ _ => by simp [freshU, State.k, State.U]))).weaken
      (by rw [Fintype.card_fin]; exact le_rfl)

private def certV : Cert F (fun x : PivotInput m n F d => Ready H x.1)
    freshV (vCost nr nc d wc H) := by
  let t := Cert.id (F := F) (P := fun p : PivotInput m n F d × (Fin d × n) => Ready H p.1.1)
  let hit := t.snd.fst.val.eqN t.fst.fst.fst.fst
  let v := t.fst.fst.fst.snd.snd.snd.getM t.snd.fst t.snd.snd
  let r := t.fst.fst.snd.fst.getM t.fst.snd.fst t.fst.snd.snd
  let p := r.inv (fun _ h => h.R _ _)
  let e := t.fst.fst.snd.fst.getM t.fst.snd.fst t.snd.snd
  let z := p.mul e (fun _ h => h.ht_p _ _) (fun _ h => h.R _ _)
  let a := hit.branch (z.restrict (fun _ h => h.1)) (v.restrict (fun _ h => h.1))
  exact (Cert.mat (P := fun x : PivotInput m n F d => Ready H x.1) (f := freshV)
    (a.congr (fun _ _ => by simp [freshV, State.k, State.V]))).weaken
      (by rw [Fintype.card_fin]; exact le_rfl)

private def takeStep (x : Work m n F d) : State m n F d :=
  (seek x.2.1).elim x.1 fun p =>
    (x.1.k + 1, freshG (x,p), freshU (x,p), freshV (x,p))

private def certNext : Cert F (fun x : Work m n F d => Ready H x)
    takeStep (nextCost nr nc d wr wc H) := by
  let t := Cert.id (F := F) (P := fun x : PivotInput m n F d => Ready H x.1)
  let k := t.fst.fst.fst.plus (Cert.num 1)
  let s := k.pair (certG.pair (certU.pair certV))
  let a := certSeek (m := m) (n := n) (F := F) (d := d) (H := H)
  exact a.optCase Cert.id.fst (s.restrict (fun _ h => h.1))

private def certTurn : Cert F (fun p : Matrix m n F × State m n F d => Valid H p)
    (fun p => turn p.1 p.2) (prepareCost nr nc wr wc H + nextCost nr nc d wr wc H + 1) :=
  certPrepare.thenDo certNext prepared

omit [Height F] in
private theorem Good.turn_ok {M : Matrix m n F} {s : State m n F d} (h : Good M s) :
    Good M (turn M s) := by
  unfold turn
  cases e : seek (residual M s.G) with
  | none => exact h
  | some p => exact h.advance (seek_some e)

/-- A single bounded program producing rank, inner inverse and the two
padded factors. The factorization guarantee requires rank at most `d`.
The rank and inner inverse guarantees have no rank hypothesis. -/
def certSolve (F : Type) [Field F] [Height F] (m n : Type) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Index m] [Index n] (d H : ℕ) :
    Cert F (fun M : Matrix m n F => ∀ i j, ht (M i j) ≤ H) (solve d)
      (solveCost (Fintype.card m) (Fintype.card n) d (Index.width m) (Index.width n) H) := by
  let P := fun M : Matrix m n F => ∀ i j, ht (M i j) ≤ H
  let init := (Cert.num (F := F) (P := P) 0).pair ((Cert.zeroM n m).pair
    ((Cert.zeroM m (Fin d)).pair (Cert.zeroM (Fin d) n)))
  let body := certTurn (m := m) (n := n) (F := F) (d := d) (H := H)
  refine Cert.loop (P := P) (init := fun _ => initial m n F d) (step := turn)
    (Fintype.card n) (fun _ M s => Good M s) (init.weaken ?_) (fun M _ => good_initial M d)
    (body.restrict ?_) (fun _ _ _ _ _ h => h.turn_ok)
  · rw [Fintype.card_fin]
    exact le_rfl
  · rintro p ⟨h,_,_,good⟩
    exact ⟨h,good⟩

end BoundedRank.LA
