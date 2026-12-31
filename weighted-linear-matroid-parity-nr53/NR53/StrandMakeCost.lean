import NR53.StrandDisplay

/-! The two find operations per correction and both single-entry appends are charged explicitly. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand

variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}

theorem fixed_bent {a : X → Strip F} {k : X → ℕ} (z : Fixed F a) (i : Fixed F k) :
    Fixed F (fun j => Cue.bent (a j) (k j)) :=
  let l := z.snd.snd.get i
  l.snd.isZero.neg.both (l.fst.eq i).neg

theorem fixed_empty : Fixed F (fun _ : X => empty) :=
  let z := Fixed.num (F:=F) (X:=X) 0
  (z.empty.pair (z.empty.pair z.empty)).pair (z.pair z.empty)

theorem paid_make (z : Paid F r A T) (w : Paid F r K T) (e : Paid F r D T)
    (h : Budget T) (g : Budget U) (v : ∀ i, (K i:ℝ) ≤ U i)
    (l : ∀ i, ((D i).1:ℝ)*U i ≤ T i) :
    Paid F r (fun i => make (A i) (K i) (D i)) T := by
  refine (z.pair (w.pair e)).seq ?_
  let y := fun i => (A i,K i,D i)
  apply Tape.paid_fold (f:=fun i => extend (A i) (K i))
    h g Paid.input.snd.snd (fixed_empty.paid y h) l
  let a := fun j : I × Links × ℕ => (y j.1,j.2.1,j.2.2)
  have b : Budget (fun j : I × Links × ℕ => U j.1) := fun j => g j.1
  have s := Paid.input (a:=a) (F:=F) (T:=fun j => U j.1)
  have x := Fixed.var (F:=F) (X:=(Strip F × ℕ × Ids) × Links × ℕ)
  have i := x.snd.snd
  have j := (x.fst.fst.snd.snd.get i).fst
  have p := Union.paid_merge s.snd.fst.fst s.fst.snd.fst s.snd.snd (j.paid a b)
    b (fun t => v t.1)
  have f := j.pushId (i.pushId x.snd.fst.snd)
  exact ((fixed_bent x.fst.fst i).paid a b |>.pair
    ((p.pair (f.paid a b)).pair s.snd.fst)).thenFixed
      (f:=fun x : Bool × Links × Links => if x.1 then x.2.1 else x.2.2)
      (Fixed.left.branch Fixed.right.fst Fixed.right.snd) b

end NR53.Reserve.Strand
