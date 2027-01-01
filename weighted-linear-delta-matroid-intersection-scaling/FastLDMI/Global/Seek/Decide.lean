import FastLDMI.Global.Seek.Result

/-! # One decision depending only on the stored predecessor and child bits -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Seek
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}


def consult (v : Axis V) (D : Finset V) (keep : Mask V) (b : Entry V W K) (A : Node V K) := do
  let n ← ref b.toNode
  let C ← ref n.scope
  let E ← ref A.scope
  let q ← ref A.rates
  let r ← ref n.rates
  let old ← ref A.tree
  let t ← ref n.tree
  let p ← ref b.run
  let _ ← ref old
  let _ ← ref t
  let _ ← ref p
  let a ← common v D C E q r
  let e ← tag v D keep C p old t
  Pulse.both a e

theorem consult_time (a : Form v γ d Q b) (A : Node V K) :
    (consult v D keep b A).time ≤ 200+159*v.len+166*mass b := by
  have t := tag_time D keep A.tree a
  have z := common_time v D b.scope A.scope A.rates b.rates
  simp only [consult,bind_time,ref_time,ref_val,Pulse.both,test_time,ite_self]
  omega

theorem Select.conditions (s : Select D keep A B₁) :
    A.scope = B₁.scope ∧ Still D B₁.scope A.rates B₁.rates := by
  cases s <;> exact ⟨rfl,by assumption⟩

theorem consult_val (a : Form v γ d Q b) (o : Live P A) (e : A.hub = b.hub) :
    (consult v D keep b A).val ↔ Select D keep A b.toNode := by
  simp only [consult,bind_val,ref_val,Pulse.both_val,common_val]
  cases A with
  | mk E h q t =>
    dsimp only at *
    subst h
    by_cases y : E = b.scope ∧ Still D b.scope q b.rates
    · obtain ⟨rfl,p⟩ := y
      exact (and_iff_right ⟨rfl,p⟩).trans (tag_val a o p)
    exact iff_of_false (fun w => y w.1) (fun w => y w.conditions)

end
end FastLDMI.Global.Seek
