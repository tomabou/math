import Rank2.Internal.Evidence
import Rank2.Internal.Sample

/-! All checks beyond the tree and the two portraits are of fixed
size, including the feedback update using the old predicted row. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge.Scene
open Surface Transfer Pencil Frag
open Forest (Tree)

variable {m : ℕ} {K : Type} [Field K] [DecidableEq K] {A : Wire}
    {T : Tree (Support.all m)} {r i j : Fin m} {M : Surface m K}

def activeF (e : Sheet A 3) : Code A Flag :=
  every fun p => both (opposite (every fun q => .isZero (e none (vector p q)))) (Rate.alive e p)

theorem activeF_iff (e : Sheet A 3) (y : A K) :
    val (activeF e) y = true ↔
      Active (Surface.lhs (ev e y)) (Surface.rhs (ev e y)) (Support.all 3) := by
  rw [activeF,val_every]
  have hh (p : Fin 3) : (∀ q, val (e none (vector p q)) y = 0) ↔
      row (Surface.lhs (ev e y)) p = 0 :=
    ⟨fun h => by ext s q; cases s; exact h q,fun h q => congrFun (congrFun h ()) q⟩
  unfold Active
  apply forall_congr'
  intro p
  rw [val_both,val_opposite,val_every,Rate.alive_iff]
  simp only [val_isZero,decide_eq_true_eq,hh,Support.all,true_implies]

def retainF (e f : Sheet A 3) : Code A Flag :=
  every fun p => every fun q =>
    either (.isZero (Sheet.wedgeF e p q)) (opposite (.isZero (Sheet.wedgeF f p q)))

theorem retainF_iff (e f : Sheet A 3) (y : A K) :
    val (retainF e f) y = true ↔ Retain (ev e y) (ev f y) := by
  rw [retainF,val_every,Retain]
  apply forall_congr'
  intro p
  rw [val_every]
  apply forall_congr'
  intro q
  rw [val_either,val_opposite,val_isZero,val_isZero,decide_eq_true_eq,decide_eq_true_eq,
    Sheet.ev_wedgeF,Sheet.ev_wedgeF,or_iff_not_imp_left]

def replaceF (p : Code A (Point 3)) (q : Code A Scalar) : Code A (Point 3) :=
  .tab ![q,p.atIdx 1,p.atIdx 2]

def reduceF (p : Code A (Point 3)) (q : Code A Scalar) : Code A (Point 3) :=
  .tab ![Code.sub (p.atIdx 0) q,p.atIdx 1,p.atIdx 2]

def rotateF (p : Code A (Point 3)) (q : Code A Scalar) : Code A (Point 3) :=
  .tab ![p.atIdx 1,p.atIdx 2,Code.sub (p.atIdx 0) q]

theorem replaceF_eq (p : Code A (Point 3)) (q : Code A Scalar) (y : A K) :
    val (replaceF p q) y = replace (val p y) (val q y) := by
  funext i; fin_cases i <;> rfl

theorem reduceF_eq (p : Code A (Point 3)) (q : Code A Scalar) (y : A K) :
    val (reduceF p q) y = reduce (val p y) (val q y) := by
  funext i; fin_cases i <;> rfl

theorem rotateF_eq (p : Code A (Point 3)) (q : Code A Scalar) (y : A K) :
    val (rotateF p q) y = rotate (val p y) (val q y) := by
  funext i; fin_cases i <;> rfl

def seenF (e : Sheet A 3) (p : Code A (Point 3)) : Code A Flag :=
  (Sheet.panel e).witnessTest p

theorem seenF_iff (e : Sheet A 3) (p : Code A (Point 3)) (y : A K) :
    val (seenF e p) y = true ↔ Seen (ev e y) (val p y) :=
  (Sheet.ev_panel e y).witness rfl

def verifyF (e f : Sheet A 3) (p : Code A (Point 3)) (q : Code A Scalar) : Code A Flag :=
  let h := Sheet.raised e 0 q
  both (activeF h) (both (retainF e h) (both (seenF e (replaceF p q)) (seenF f (reduceF p q))))

theorem verifyF_iff (e f : Sheet A 3) (p : Code A (Point 3)) (q : Code A Scalar) (y : A K) :
    val (verifyF e f p q) y = true ↔ Valid (ev e y) (ev f y) (val p y) (val q y) := by
  dsimp only [verifyF]
  rw [val_both,val_both,val_both,activeF_iff,retainF_iff,seenF_iff,seenF_iff,replaceF_eq,
    reduceF_eq,Sheet.ev_raised,Valid]

abbrev Verify := Both (Face 3) (Both (Point 3) (Both Scalar Portrait))
def verify : Code Verify Flag :=
  let V := (Code.snd.seq .snd : Code Verify (Both Scalar Portrait))
  .seq (.pair ((V.seq .snd).seq .fst) (verifyF (Sheet.view .fst)
    (Sheet.view ((V.seq .snd).seq .snd)) (.seq .snd .fst) (V.seq .fst))) (both .fst .snd)

theorem verify_iff (L N : Surface 3 K) (v : Fin 3 → K) (x : K) (f : Bool) :
    val verify (L,v,x,f,N) = true ↔ f = true ∧ Valid L N v x := by
  simp only [verify,val_seq,val_pair,val_fst,val_snd]
  rw [val_both,val_fst,val_snd,verifyF_iff]
  rfl

def passes : Code (Face 3) Flag := (Sheet.panel (Sheet.view .arg)).localTest

theorem passes_iff (T : Tree (Support.all m)) (M : Surface m K) (r i j : Fin m) :
    val passes (picture T M r i j) = true ↔ Hint T M r i j :=
  ((Sheet.ev_panel (Sheet.view (Code.arg : Code (Face 3) (Face 3)))
    (picture T M r i j)).localTest).trans
      ((Bundle.triple_cover r i j).local_iff (a := T.predicted M.mid M.rhs)
        (B := M.mid) (b := M.rhs))

end Rank2.Internal.Bridge.Scene
