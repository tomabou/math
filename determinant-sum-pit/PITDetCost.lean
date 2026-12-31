import PITDeterminant

/-!
# Costed determinant program

The only matrix solver here is the existing certified implementation.
The pivot scan, matrix rebuild, sign test and accumulator are explicit.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.PIT.Det
open Algorithm
open scoped Classical

variable {m : ℕ} {F : Type} [Field F] [Height F]

def findCost (m I : ℕ) :=
  (m*m+1)*((9+(9+1+(10+I+1+1+3+1)+1)+1+1)+3+2)

def advanceCost (m I B : ℕ) :=
  let factor := 8+10+(10+I+1)+1
  let prod := 5+factor+B+I+1
  7 + ((m*m+1)*64 + prod + 1) + 1

def stepCost (m H : ℕ) :=
  let I := invHeight m H
  let prep := 1 + (3+(LA.solveCost m m 0 1 1 H+1+1)+1) + 1
  prep + (findCost m I + 2 + advanceCost m I (m*I) + 1) + 1

def loopCost (m H : ℕ) := 5 + (m+1)*(2+stepCost m H+1+2)

def detCost (m H : ℕ) :=
  let full := LA.solveCost m m 0 1 1 H+1+(m+1)+1
  full + (loopCost m H+1+1+m*invHeight m H+1) + 1 + 1

def Ready (I B : ℕ) (w : Work m F) := MBound I w.2 ∧ ht w.1.2.2 ≤ B

def certFind (I B : ℕ) :
    Cert F (Ready (F := F) (m := m) I B) find (findCost m I) := by
  let P (q : Work m F × Pair m) := Ready I B q.1
  let x := Cert.id (F := F) (P := P)
  let k := x.snd.fst
  let i := x.snd.snd
  let t := x.fst.fst.fst
  let a := x.fst.snd.getM k i
  let nz := (a.isZero (s := I) (fun q h => h.1 _ _)).branch
    (Cert.none (Y := Pair m)) (x.snd.some.restrict fun _ h => h.1)
  let large := (i.val.lt t).branch Cert.none (nz.restrict fun _ h => h.1)
  let body := (k.val.eqN t).branch (large.restrict fun _ h => h.1) Cert.none
  exact (Cert.scan (P := Ready I B) (f := candidate) body).weaken (by
    simp only [Pair,Fintype.card_prod,Fintype.card_fin]
    exact le_rfl)

private def certNext (P : Work m F × Pair m → Prop) :
    Cert F P (fun q => next q.1.1.2.1 q.2.1 q.2.2) ((m*m+1)*64) := by
  let Q (u : (Work m F × Pair m) × Pair m) := P u.1
  let x := Cert.id (F := F) (P := Q)
  let a := x.snd.fst
  let b := x.snd.snd
  let k := x.fst.snd.fst
  let i := x.fst.snd.snd
  let M := x.fst.fst.fst.snd.fst
  let unit := (b.eqI k).branch Cert.one Cert.zero
  let keep := (a.eqI i).branch ((M.getM k b).restrict fun _ h => h.1)
    ((M.getM a b).restrict fun _ h => h.1)
  let entry := (a.eqI k).branch (unit.restrict fun _ h => h.1) (keep.restrict fun _ h => h.1)
  let act (q : Work m F × Pair m) := next q.1.1.2.1 q.2.1 q.2.2
  exact (Cert.mat (P := P) (f := act) (entry.congr (by
    intro q _
    simp [act,next]))).weaken (by rw [Fintype.card_fin]; exact le_rfl)

def certAdvance (I B : ℕ) :
    Cert F (fun q : Work m F × Pair m => Ready I B q.1)
      (fun q => advance q.1 q.2) (advanceCost m I B) := by
  let P (q : Work m F × Pair m) := Ready I B q.1
  let x := Cert.id (F := F) (P := P)
  let k := x.snd.fst
  let i := x.snd.snd
  let a := x.fst.snd.getM k i
  let neg := a.neg (s := I) (fun _ h => h.1 _ _)
  let factor := ((k.eqI i).branch (a.restrict fun _ h => h.1)
    (neg.restrict fun _ h => h.1)).congr
      (g := fun q => signed q.1.2 q.2.1 q.2.2) (by intro q _; simp [signed])
  let add := x.fst.fst.fst.plus (Cert.num 1)
  let prod := x.fst.fst.snd.snd.mul factor (s := B) (t := I)
    (fun _ h => h.2) (fun _ h => signed_height h.1 _ _)
  exact add.pair ((certNext P).pair prod)

def certStep (H : ℕ) :
    Cert F (Bounded (F := F) (m := m) H (m * invHeight m H)) step (stepCost m H) := by
  let I := invHeight m H
  let B := m*I
  let r := Cert.id (F := F) (P := Bounded (F := F) (m := m) H B)
  let a := r.snd.fst.thenDo ((certSolve 0 H).snd.fst) (fun _ h => h.1)
  let w := Cert.id (F := F) (P := Ready (F := F) (m := m) I B)
  let change := (certFind (F := F) (m := m) I B).optCase
    (w.fst.restrict fun _ h => h.1) ((certAdvance I B).restrict fun _ h => h.1)
  exact (r.pair a).thenDo change (fun _ h => ⟨pivot_height h.1,h.2⟩)

def certLoop (H : ℕ) :
    Cert F (fun M : Mat m m F => MBound H M) (fun M => loop M m) (loopCost m H) := by
  let P (M : Mat m m F) := MBound H M
  let I (k : ℕ) (_ : Mat m m F) := Bounded (m := m) (F := F) H (k * invHeight m H)
  let x := Cert.id (F := F) (P := P)
  let init := (Cert.num 0).pair (x.pair Cert.one)
  let Q (q : Mat m m F × State m F) := P q.1 ∧ ∃ i < m, I i q.1 q.2
  let y := Cert.id (F := F) (P := Q)
  refine Cert.loop (P := P) (init := start) (step := fun _ => step) m I init ?_
    (y.snd.thenDo (certStep H) ?_) ?_
  · exact fun _ h => ⟨h,by change ht (1 : F) ≤ _; simp⟩
  · rintro q ⟨_,i,lt,h⟩
    exact ⟨h.1,h.2.trans (Nat.mul_le_mul_right _ lt.le)⟩
  · intro i _ _ _ v h
    change Bounded H ((i+1)*invHeight m H) (step v)
    rw [Nat.succ_mul]
    exact step_height h

/-- Specification by the mathematical determinant, implementation by a
rank computation, m bounded iterations, and a scalar reciprocal. -/
def certDet (H : ℕ) :
    Cert F (fun M : Mat m m F => MBound H M) Matrix.det (detCost m H) := by
  let full := (certRank (F := F) (r := m) (c := m) H).eqN (Cert.num m)
  let acc := (certLoop (F := F) (m := m) H).snd.snd
  let inv := acc.inv (s := m*invHeight m H) (fun _ h => (loop_height h m).2)
  exact (full.branch (inv.restrict fun _ h => h.1) Cert.zero).congr (fun M _ => correct M)

section Polynomial
variable {X : Type} {size M H : X → ℕ}

theorem poly_detCost (hm : PBound size M) (hh : PBound size H) :
    PBound size (fun x => detCost (M x) (H x)) := by
  let c := fun k => PBound.const (s := size) k
  have hi := pbound_invHeight hm hh
  have hb := hm.mul hi
  have solve := LA.poly_solveCost hm hm (c 0) (c 1) (c 1) hh
  have area := (hm.mul hm).add (c 1)
  have nz := (((((c 10).add hi).add (c 1)).add (c 1)).add (c 3)).add (c 1)
  have test := ((((c 9).add (((c 10).add nz).add (c 1))).add (c 1)).add (c 1))
  have scan := area.mul ((test.add (c 3)).add (c 2))
  have sign := (((c 18).add (((c 10).add hi).add (c 1))).add (c 1))
  have mul := ((((c 5).add sign).add hb).add hi).add (c 1)
  have adv := ((c 7).add (((area.mul (c 64)).add mul).add (c 1))).add (c 1)
  have prep := ((c 1).add (((c 3).add ((solve.add (c 1)).add (c 1))).add (c 1))).add (c 1)
  have step := (prep.add (((scan.add (c 2)).add adv).add (c 1))).add (c 1)
  have loop := (c 5).add ((hm.add (c 1)).mul ((((c 2).add step).add (c 1)).add (c 2)))
  have full := ((solve.add (c 1)).add (hm.add (c 1))).add (c 1)
  exact ((full.add ((((loop.add (c 1)).add (c 1)).add hb).add (c 1))).add (c 1)).add (c 1)

end Polynomial
end BoundedRank.PIT.Det
