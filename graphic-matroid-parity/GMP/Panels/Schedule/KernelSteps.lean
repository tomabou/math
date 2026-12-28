import GMP.Panels.Schedule.Kernel

namespace GMP.Panels.Kernel

open GMP.Cost Commit Stack


variable {S : Type} (p : Trial (Aux × S))
  {draft : Commit.Draft} {A : Assets} {w : S} {installed : Installed} {n : ℕ}

def bill (first second third : ℕ) := first + (second + (1+third+1) + 1) + 1

def input (A : Assets) (x : Installed) (w : S) : Stack.Input (Aux × S) :=
  ((A.1,x.2.2),((x.1.1,w),x.1.2),x.2.1,A.2.1)

def decodeWith (q : Decoder) (A : Assets) (z : Stack.Result (Aux × S)) :=
  let log : Log := z.1.1.1.1.1.1.1
  q ((A.2.2.1,log.1.2),A.2.2.2,z.1.2.2)

abbrev decode := decodeWith (S := S) GMP.Shell.Close.run

private theorem framed {A B W : Type} {f : A → Run B} {a : A} {b : B} {n : ℕ}
    (hold : W) (run : f a = (b,n)) : frame f (hold,a) = ((hold,b),n) := by
  simp only [frame,run]

private theorem both {X Y Z : Type} (f : X → Run Y) (g : Y → Run Z)
    {a : Run X} {x : X} {y : Y} {l r : ℕ} (ha : a = (x,l)) (hf : f x = (y,r)) :
    Cost.bind a (fun z => Cost.bind (f z) g) = ((g y).1,l+(r+(g y).2+1)+1) := by
  simp only [Cost.bind,ha,hf]

private theorem exact_sweep {out : Stack.Result (Aux × S)} {price : ℕ}
    (accepted : (Stack.pass p).run (input A installed w) = (out,price)) :
    sweep p ((w,A),installed) = (((A.1.2,A.2.2),out),price) :=
  framed (A.1.2,A.2.2) accepted

private theorem finish_eq (q : Decoder) (A : Assets) (out : Stack.Result (Aux × S)) :
    finishWith q ((A.1.2,A.2.2),out) =
      (((decodeWith q A out).1,decide (out.2 = A.1.2)),1+(decodeWith q A out).2+1) := by
  rfl

theorem evaluation (start : Commit.boot draft = (installed,n))
    {out : Stack.Result (Aux × S)} {price : ℕ}
    (accepted : (Stack.pass p).run (input A installed w) = (out,price)) :
    run p ((w,A),draft) =
      (((decode A out).1,decide (out.2 = A.1.2)),bill n price (decode A out).2) := by
  have eq := both (sweep p) (finishWith GMP.Shell.Close.run) (framed (w,A) start) (exact_sweep p accepted)
  rw [finish_eq] at eq
  exact eq

end GMP.Panels.Kernel
