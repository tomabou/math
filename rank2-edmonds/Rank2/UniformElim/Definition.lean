import Rank2.UniformMM.Compile
import Rank2.Gauss

/-! Uniform elimination. All arrays have consecutive ordinal indices.
The row split and the merge emit concrete reads by shifts and comparisons.
The only input-dependent branch of the elimination is the scalar pivot. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM UniformMM.Emission

abbrev Answer (h w : ℕ) := Shape.pair .index (Grid w h)
abbrev Solve (h w : ℕ) := Emit (Grid h w) (Answer h w)
abbrev Half (h w : ℕ) := Shape.pair (Grid (h+h) w) (Answer h w)
abbrev Two (h w : ℕ) := Shape.pair (Half h w) (Answer h w)

structure Kit (h w : ℕ) where
  ij : UniformMM.Product h h w
  ii : UniformMM.Product h w h
  ji : UniformMM.Product w h h

variable {A B D : Shape} {h w : ℕ}

def call {X : Shape} (f : Emit (.pair A B) D) (a : Emit X A) (b : Emit X B) :=
  (a.pair b).seq f

def top : Emit (Grid (h+h) w) (Grid h w) :=
  matrix fun i j => arg.get (Fin.castAdd h i) j

def bottom : Emit (Grid (h+h) w) (Grid h w) :=
  matrix fun i j => (arg.get (Fin.natAdd h i) j).charge 1

def diff : Emit (.pair (Grid h w) (Grid h w)) (Grid h w) :=
  matrix fun i j => op .sub (fst.get i j) (snd.get i j)

def catAt (i : Fin w) (u : Fin (h+h)) : Emit (.pair (Grid w h) (Grid w h)) .num :=
  if e : u.val < h then (fst.get i ⟨u.val,e⟩).charge 1
  else (snd.get i ⟨u.val-h,by omega⟩).charge 2

def cat : Emit (.pair (Grid w h) (Grid w h)) (Grid w (h+h)) :=
  matrix catAt

def tr : Emit (Grid h w) (Grid w h) := matrix fun i j => arg.get j i

def residual (k : Kit h w) : Emit (Half h w) (Grid h w) :=
  let a := (fst : Emit (Half h w) _).seq top
  let b := (fst : Emit (Half h w) _).seq bottom
  let p := (snd : Emit (Half h w) _).seq snd
  call diff b (call k.ii (call k.ij b p) a)

def merge (k : Kit h w) : Emit (Two h w) (Grid w (h+h)) :=
  let orig := (fst : Emit (Two h w) _).seq fst
  let a := orig.seq top
  let b := orig.seq bottom
  let p := (fst : Emit (Two h w) _).seq (snd.seq snd)
  let q := (snd : Emit (Two h w) _).seq snd
  let z := call diff q (call k.ji p (call k.ij a q))
  call cat (call diff p (call k.ji z (call k.ij b p))) z

def combine (k : Kit h w) : Emit (Two h w) (Answer (h+h) w) :=
  pair (plus (fst.seq (snd.seq fst)) (snd.seq fst)) (merge k)

def split (k : Kit h w) (p : Solve h w) : Solve (h+h) w :=
  (top.seq p).keep (((residual k).seq p).keep (combine k))

def flip (p : Solve h w) : Solve w h :=
  (tr.seq p).seq (pair fst (snd.seq tr))

def leaf : Solve 1 1 :=
  let x : Emit (Grid 1 1) .num := arg.get 0 0
  Emission.cond (isZero x)
    (pair (number 0) (matrix fun _ _ => zero))
    (pair (number 1) (matrix fun _ _ => op .div one x))

def kit (C : Config) (n h w : ℕ) : Kit h w :=
  ⟨C.build n h h w, C.build n h w h, C.build n w h h⟩

structure Engine where
  side : ℕ
  prog : Solve side side

def next (C : Config) (E : Engine) : Engine :=
  let m := E.side
  let n := m+m
  let p := split (kit C n m m) E.prog
  ⟨n,(split (kit C n m n) (flip p)).charge 4⟩

def tower (C : Config) : ℕ → Engine
  | 0 => ⟨1,leaf.charge 2⟩
  | t+1 => next C (tower C t)

def resize (h w : ℕ) (E : Engine) : Solve h w :=
  ((UniformMM.resize E.side E.side arg).seq E.prog).seq
    (pair fst (snd.seq (UniformMM.resize w h arg)))

def build (C : Config) (n h w : ℕ) : Solve h w :=
  let d := clock 2 n
  (resize h w (tower C d.val)).charge (d.work+4)

def Solves (B : Config) (C : ℕ) (D s : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (h w : ℕ), h ≤ n → w ≤ n →
    let p := build B n h w
    ∃ t, Elim.Gauss p.code t (4*n) (C*(4*n)) ∧ ((p.work+t:ℕ):ℝ) ≤ D*(n:ℝ)^s

end Rank2.UniformElim
