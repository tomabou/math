import GMP.Near.Tiny.Select

/-!
# Charging a compiled subroutine on the size of its actual input
-/

namespace GMP.Near.Micro

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

variable {X Y Z : Type} {f : X → Y} {g : Y → Z} {w : X → ℕ} {v : Y → ℕ}

theorem Poly.follow {t : Y → ℕ} (h : Poly v t) (p : Poly w (fun x => v (f x))) :
    Poly w (fun x => t (f x)) := by
  obtain ⟨c,d,le⟩ := h
  exact ((Poly.const w c).mul ((p.plus 1).power d)).mono (fun x => le _)

def Code.thenRun (p : Code w f) (q : Code v g) (le : Poly w (fun x => v (f x))) :
    Code w (fun x => g (f x)) where
  run x := Cost.bind (p.run x) q.run
  checked := .output (.pipe p.checked (.frame q.checked)) (.split .arg .snd)
  value x := by rw [Cost.bind_val,q.value,p.value]
  time := by
    refine ((p.time.add (q.time.follow le)).plus 1).mono ?_
    intro x
    rw [Cost.bind_cost,p.value]

end GMP.Near.Micro

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

def coordCode (t : ℕ) : Code taskSize (fun x => coord x t) := by
  let hd : Code taskSize (fun x => (x.1,x.2.1.2.1)) := Code.fixed _ (by fixed_formula)
  let p := hd.both ((Code.number _ t).both (componentCode t))
  let q := p.map (g := fun y => (y.1.1,y.1.2,y.2)) (by fixed_formula)
  exact q.thenRun chooseCode (taskPoly.plus t)

def codeJoin {X : Type} {w p a b c d : X → ℕ} (u : Code w p)
    (i : Code w a) (j : Code w b) (k : Code w c) (l : Code w d) :
    Code w (fun x => join (p x) (a x,b x,c x,d x)) :=
  (((((l.mul u).add k).mul u).add j).mul u).add i

def labelCode : Code taskSize label := by
  let u : Code taskSize (fun x => unitSize x.1) := Code.fixed _ (by fixed_formula)
  unfold label
  exact codeJoin u (coordCode 0) (coordCode 1) (coordCode 2) (coordCode 3)

theorem labelPoly : Poly taskSize label :=
  (cellPoly.change Prod.fst (fun _ => Nat.le_add_right _ _)).mono (fun x => (label_lt x).le)

end GMP.Near.Tiny
