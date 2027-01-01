import FastLDMI.Frontier.Choose
import FastLDMI.Numeric.Entry.Code.Blocks

/-!
# Scalar pseudocode for a pending record

Both stored matrices are tables of scalar cells. The linear update
tabulates one product row before patching the table. Allocations,
index comparisons and reads are charged by the same typed program.
-/

namespace FastLDMI.Polar.Frontier.Storage

open Numeric.Entry.Code Numeric.Entry.Code.Expr
open Matrix
open scoped Matrix

noncomputable section
variable {K A : Type} [Field K] {m : ℕ}

abbrev Square (m : ℕ) (K : Type) := Matrix (Fin m) (Fin m) K
abbrev Raw (m : ℕ) (K : Type) := Fin m × Fin m × Square m K × Square m K

def store (p : Packet (Fin m) K) : Raw m K := (p.initial,p.hub,p.linear,p.skew)

def read (p : Raw m K) : Packet (Fin m) K := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩

def eadd {f g : A → K} (p : Expr K f) (q : Expr K g) :
    Expr K (fun x => f x + g x) := .seq (.pair p q) (.atom .add)
def emul {f g : A → K} (p : Expr K f) (q : Expr K g) :
    Expr K (fun x => f x * g x) := .seq (.pair p q) (.atom .mul)
def eneg {f : A → K} (p : Expr K f) :
    Expr K (fun x => -f x) := .seq p (.atom .neg)

def cell {f : A → Square m K} {i j : A → Fin m}
    (p : Expr K f) (a : Expr K i) (b : Expr K j) :
    Expr K (fun x => f x (i x) (j x)) :=
  .lookup (B:=Fin m) (C:=Fin m) (D:=K) p a b

def mat {f : A → Square m K}
    (p : Expr K (fun x : (A × Fin m) × Fin m => f x.1.1 x.1.2 x.2)) :
    Expr K f := .table (.ix m) (.table (.ix m) p)

def tab {f : A → Fin m → K} (p : Expr K (fun x : A × Fin m => f x.1 x.2)) :
    Expr K f := .table (.ix m) p

def diagonal (K : Type) [Field K] (m : ℕ) (A : Type) :
    Expr K (fun _ : A => (1 : Square m K)) := by
  let x := here (K:=K) ((A × Fin m) × Fin m)
  exact mat (.correct (.branch (x.l.r.eq x.r (.ix m)) (.one _) (.zero _)) (by
    intro i; simp [Matrix.one_apply]))

def blank (K : Type) [Field K] (m : ℕ) (A : Type) :
    Expr K (fun _ : A => (0 : Square m K)) := mat (.zero _)

def init (K : Type) [Field K] (m : ℕ) :
    Expr K (fun x : Fin m => store (Packet.start K x)) :=
  .pair (.here _) (.pair (.here _) (.pair (diagonal K m _) (blank K m _)))

def switch (K : Type) [Field K] (m : ℕ) :
    Expr K (fun x : Raw m K × Fin m => store ((read x.1).choose x.2)) :=
  let x := here (K:=K) (Raw m K × Fin m)
  .pair x.l.l (.pair x.r x.l.r.r)

def patch (K : Type) [Field K] (m : ℕ) :
    Expr K (fun x : Raw m K × (Fin m → K) => store ((read x.1).add x.2)) := by
  let ctx := Raw m K × (Fin m → K)
  let p := here (K:=K) ctx
  let x := here (K:=K) ((ctx × Fin m) × Fin m)
  let i := x.l.r
  let j := x.r
  let b := x.l.l.l.r.l
  let r := x.l.l.r
  let W := x.l.l.l.r.r.r
  let a := Expr.branch (b.eq j (.ix m)) (.one _) (.zero _)
  let c := Expr.branch (b.eq i (.ix m)) (.one _) (.zero _)
  let u := emul (eneg (r.get i)) a
  let v := emul c (eneg (r.get j))
  refine .pair p.l.l (.pair p.l.r.l (.pair p.l.r.r.l
    (mat (f := fun w : ctx => ((read w.1).add w.2).skew)
      (.correct (eadd (.sub u v) (cell W i j)) ?_))))
  intro t
  simp [Packet.add,read,spoke,vecMulVec_apply,Star.delta]
  split <;> simp

end
end FastLDMI.Polar.Frontier.Storage
