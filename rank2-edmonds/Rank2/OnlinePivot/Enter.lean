import Rank2.PivotLocal.Enter
import Rank2.OnlineBatch.Prefix
import Rank2.OnlineBatch.Masks
import Rank2.OnlineBatch.Pin

/-! Prepare a masked pencil, run the charged evaluation and return
the point from the last stage. The dense first product pays for
enumerating the full ambient support, also when a side is empty. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Rank2.OnlinePivot
open Large Large.Batch Online Online.Batch PivotLocal
variable {N w H G d n p m a c : ℕ} {u : Scheme N w H G} {q : Walk d n p m}

local macro "evaluation_fee" : tactic => `(tactic| (apply of_decide_eq_true; rfl))

section
variable {A B C : Wire}

theorem pairFirst {x : Code A B} {y : Code A C} (h : AtLeast x a) : AtLeast (x.pair y) a :=
  AtLeast.pair h (AtLeast.none _)

theorem pairLast {x : Code A B} {y : Code A C} (h : AtLeast y a) : AtLeast (x.pair y) a :=
  AtLeast.weaken (AtLeast.pair (AtLeast.none _) h) (Nat.le_add_left ..)

theorem seqFirst {x : Code A B} {y : Code B C} (h : AtLeast x a) : AtLeast (x.seq y) a :=
  AtLeast.seq h (AtLeast.none _)

theorem seqLast {x : Code A B} {y : Code B C} (h : AtLeast y a) : AtLeast (x.seq y) a :=
  AtLeast.weaken (AtLeast.seq (AtLeast.none _) h) (Nat.le_add_left ..)

end

theorem evaluation_price (f : SchemeEC u) (n p : ℕ) (S : Finset (Fin m)) :
    AtLeast (Evaluate.code u n p S) (width m) := by
  have hp : AtLeast (u.mm (I:=Fin n) (J:=Line m) (S:=Fin p)) (width m) :=
    AtLeast.weaken f.paid (by simp only [width,line_size,Fintype.card_fin];omega)
  unfold Evaluate.code
  intro K _ _ h x
  exact pairFirst (seqFirst (pairLast (seqLast hp))) h x

def diagonalEC (n p : ℕ) (S : Finset (Fin m)) :
    EC (Evaluate.diagonal n p S) 1024 10 := by
  let g : EC (PutMask.buildSet (W:=Evaluate.Input n p m) S) 1024 4 :=
    EC.buildSet S (by evaluation_fee)
  emit_ec [g]

@[macro_inline] def evaluationEC (f : SchemeEC u) (n p : ℕ) (S : Finset (Fin m)) :
    EC (Evaluate.code u n p S) 1024 512 := by
  let b : EC (.seq .fst .fst : Code (Evaluate.Input n p m) (Rect n p)) 1024 3 := by emit_ec
  let l : EC (.seq .fst (.seq .snd .fst) :
      Code (Evaluate.Input n p m) (Mat (Fin n) (Line m))) 1024 5 := by emit_ec
  let r : EC (.seq .fst (.seq .snd .snd) :
      Code (Evaluate.Input n p m) (Mat (Line m) (Fin p))) 1024 5 := by emit_ec
  let t := diagonalEC n p S
  let a := SchemeEC.plus b
    (f.times (f.times l t (by evaluation_fee)) r (by evaluation_fee)) (by evaluation_fee)
  let q := f.pinv a (by evaluation_fee)
  let i := ident (A:=Evaluate.Input n p m) (Line m) (c:=1024) (by evaluation_fee)
  let z := SchemeEC.minus i i (by evaluation_fee)
  let v := f.times r q (by evaluation_fee)
  let l₁ := SchemeEC.minus l
    (f.times a (f.times q l (by evaluation_fee)) (by evaluation_fee)) (by evaluation_fee)
  let c₁ := SchemeEC.minus z (f.times v l (by evaluation_fee)) (by evaluation_fee)
  let r₁ := SchemeEC.minus r (f.times v a (by evaluation_fee)) (by evaluation_fee)
  exact (l₁.pair (c₁.pair r₁)).mono le_rfl (by evaluation_fee)

@[macro_inline] def entryEC (f : SchemeEC u) (d n p m : ℕ) :
    EC (enter u d n p m) 1026 600 := by
  have hs : (Online.Batch.full (Fin m)).val = active (Support.all m) := by
    rw [full_value]
    ext i
    rw [active_iff]
    exact iff_of_true (Finset.mem_univ _) rfl
  let t : EC (Evaluate.code u n p (active (Support.all m))) 1026 515 :=
    EC.prepare (p:=Evaluate.code u n p) (fun _ => Online.Batch.full (Fin m))
      hs (full_cost _) rfl (evaluationEC f n p)
      (AtLeast.weaken (evaluation_price f _ _ _) (by simp [width]))
  let r : EC (Masking.stack d n p m) 1026 64 := by emit_ec
  exact (EC.fst.pair ((EC.snd.seq (EC.snd.seq EC.snd)).pair (r.seq t))).mono le_rfl (by decide)

theorem search_price (f : SchemeEC u) (q : Walk d n p m) :
    AtLeast (search u q) (width m) :=
  seqFirst (pairLast (pairLast (seqLast (evaluation_price f n p _))))

@[macro_inline] def searchEC (f : SchemeEC u) (e : EC q c a)
    (hc : 1026 ≤ c) : EC (search u q) c (600+(a+3+1)+1) :=
  ((entryEC f d n p m).mono hc le_rfl).seq (e.seq (EC.snd.seq EC.fst))

end Rank2.OnlinePivot
