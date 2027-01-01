import FastLDMI.Blocking.Pipe.Scalar.Paint

/-! Repainting uses one minimum and one pass, even when all names lie in the same class. The fallback index is local. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable (K : Type) [Field K] [DecidableEq K]

def firstOr (d : Axis I) (p : Search I) (i : I) :=
  (argmin d p).getD i

theorem firstOr_eq : firstOr o.axis (o.key,U) i = pin U i := by
  have h := argmin_ok (o:=o) (U:=U)
  unfold firstOr
  cases e : argmin o.axis (o.key,U) with
  | none =>
    rw [e] at h
    change U = ∅ at h
    subst U;simp [pin]
  | some a =>
    rw [e] at h
    obtain ⟨t,v⟩ := h
    have n : U.Nonempty := ⟨a,t⟩
    rw [pin,dif_pos n]
    exact le_antisymm (v _ (min'_mem _ _)) (min'_le _ _ t)

def pinCode (d : Axis I) : Code K (225*(d.len+1))
    (fun x : Search I × I => firstOr d x.1 x.2) := by
  let z := Code.input K (Search I × I)
  refine Code.asFunction (Code.cap (Code.option (z.first.seq (argminCode K d)) z.last
    (Code.right K _ I)) ?_) ?_
  · simp only [Atom.time];omega
  intro x
  dsimp only [firstOr,id_eq]
  cases argmin d x.1 <;> rfl

abbrev Labeling (I : Type) := Search I × (I → I)

def fresh (d : Axis I) (x : Labeling I) (i : I) :=
  if i ∈ x.1.2 then firstOr d x.1 i else x.2 i

def repaintCode (d : Axis I) : Code K (400*(d.len+1)) (fresh d) := by
  let z := Code.input K (Labeling I)
  let t := Code.input K (((Labeling I) × Option I) × I)
  let p := t.first.last
  let q := Code.option p t.last (Code.right K _ I)
  let r := Code.branch (t.first.first.first.last.mem d t.last) q
    (t.first.first.last.atIdx d t.last)
  refine Code.asFunction (Code.cap (Code.bind (z.first.seq (argminCode K d))
    (Code.tab d r)) ?_) ?_
  · simp only [Atom.time];ring_nf;omega
  intro x;funext i
  simp only [fresh,firstOr,id_eq,decide_eq_true_eq]
  cases argmin d x.1 <;> rfl

theorem fresh_eq : fresh o.axis ((o.key,U),φ) = repaint U φ := by
  funext i
  simp only [fresh,firstOr_eq,repaint]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
