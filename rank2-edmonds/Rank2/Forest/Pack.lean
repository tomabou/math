import Rank2.Forest.Endpoint
import Rank2.Forest.Bank

/-! Explicit chart packing. A sparse base lookup may cost more than a
factor lookup. Every factor entry is a primitive matrix-cell expression. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Merge Code Run

structure Access (A : Wire) (α : Type) (s : ℕ) where
  center : Fin s → Code A Scalar
  core : Bank A (Line s) (Line s)
  base : α → Code A Scalar
  left : Bank A α (Line s)
  right : Bank A (Line s) α

variable {α K : Type} [Field K] [DecidableEq K] {s u h w : ℕ} {g : Gauge K}
    {A : Wire} {x : A K} {F : Family α s K} {l : List (Test α)} {q : Access A α s}

structure Ready (g : Gauge K) (q : Access A α s) (x : A K)
    (F : Family α s K) (w h : ℕ) : Prop where
  center : ∀ i, Gives g (q.center i) x (F.center i) 16 h
  core : Delivers g q.core x F.core 16 h
  base : ∀ p, Gives g (q.base p) x (F.base p) w h
  left : Delivers g q.left x F.left 16 h
  right : Delivers g q.right x F.right 16 h

theorem Ready.bounded (hr : Ready g q x F w h) : F.Bounded g h :=
  ⟨fun i => (hr.center i).small,hr.core.small,fun i => (hr.base i).small,hr.left.small,hr.right.small⟩

namespace Access

def constant (q : Access A α s) : Atom α → Code A Scalar
  | .zero => .lit false
  | .one => .lit true
  | .minus => .sub (.lit false) (.lit true)
  | .ref p => q.base p

def pre (q : Access A α s) (a : Atom α) (i : Line s) : Code A Scalar :=
  match a with
  | .ref p => q.left p i
  | _ => .lit false

def post (q : Access A α s) (i : Line s) (a : Atom α) : Code A Scalar :=
  match a with
  | .ref p => q.right i p
  | _ => .lit false

theorem constant_ok (hr : Ready g q x F w h) (hh : 7 ≤ h) (a : Atom α) :
    Gives g (q.constant a) x (Atom.value F.base a) (w+3) h := by
  cases a with
  | zero => exact (Gives.zero ..).weaken (by omega) (by omega)
  | one => exact (Gives.one ..).weaken (by omega) (by omega)
  | minus =>
    simpa only [zero_sub,constant,Atom.value] using ((Gives.zero g x).sub (Gives.one g x)).weaken
      (by omega : 1+(1+1) ≤ w+3) hh
  | ref p => exact (hr.base p).weaken (by omega) le_rfl

theorem pre_ok (hr : Ready g q x F w h) (hh : 7 ≤ h) (a : Atom α) (j : Line s) :
    Gives g (q.pre a j) x (F.pre a j) 16 h := by
  cases a <;> first | exact (Gives.zero g x).weaken (by decide) (by omega) | exact hr.left _ _

theorem post_ok (hr : Ready g q x F w h) (hh : 7 ≤ h) (i : Line s) (a : Atom α) :
    Gives g (q.post i a) x (F.post i a) 16 h := by
  cases a <;> first | exact (Gives.zero g x).weaken (by decide) (by omega) | exact hr.right _ _

def pack (q : Access A α s) (l : List (Test α)) (u : ℕ) : Code A (Chart s 2 u 3) :=
  .pair (.pair (.tab q.center) (matrix q.core))
    (.pair (.tab fun j => q.constant (slot l u j))
      (.pair (matrix fun j i => q.pre (slot l u j) i)
        (matrix fun i j => q.post i (slot l u j))))

def work (s u w : ℕ) := (u+1)*(1600*(s+1)+16*w)

theorem pack_ok (hr : Ready g q x F w h) (hh : 7 ≤ h) (hw : weight l ≤ u)
    (he : Clear F.base l) (hs : s ≤ u) :
    Meets ((q.pack l u).run (height g) x) (F.chart l u) (work s u w) h ∧
    Good g h (F.chart l u) := by
  have hx := Code.tab_meets (fun i => (hr.center i).meets)
  have hz := Code.tab_meets (fun j => (constant_ok hr hh (slot l u j)).meets)
  let P : Matrix (Slot u 3) (Line s) K := Matrix.of fun j i => F.pre (slot l u j) i
  let Q : Matrix (Line s) (Slot u 3) K := Matrix.of fun i j => F.post i (slot l u j)
  have hp : Delivers g (fun j i => q.pre (slot l u j) i) x P 16 h :=
    fun j i => pre_ok hr hh _ _
  have hq : Delivers g (fun i j => q.post i (slot l u j)) x Q 16 h :=
    fun i j => post_ok hr hh _ _
  have ht := pair_meets (pair_meets hx hr.core.pack)
    (pair_meets hz (pair_meets hp.pack hq.pack))
  refine ⟨ht.weaken ?_ (by omega),Family.good hr.bounded hh hw he⟩
  simp only [Line,Slot,Fintype.card_prod,Fintype.card_fin,matCost,work]
  have hb := Nat.mul_le_mul_left s hs
  ring_nf at hb ⊢
  omega

end Access
end Rank2.Forest.Circuit
