import FastLDMI.Blocking.Pipe.Tier.LiteStamps

/-! Packed speculative masks. A mask is realized on one page. A color array outside that page is never read. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] {T₀ : Finset I}
variable {width depth : ℕ}

structure Tag (I : Type) where
  bits : Finset I
  low : Option I

def view (H : Finset I) (φ : I → I) := fun i => if i ∈ H then φ i else i

theorem visible (h : i ∈ H) (φ : I → I) : view H φ i = φ i := if_pos h

namespace Tag

def project (H U : Finset I) := Tag.mk (H ∩ U) (lowest U)
def vacant (I : Type) : Tag I := ⟨∅,none⟩

theorem empty_ok (H : Finset I) : project H ∅ = vacant I := by simp [project,vacant,lowest]

theorem pin_ok (H U : Finset I) (k : I) : (project H U).low.getD k = pin U k :=
  assign U k

def union (H : Finset I) (x y : Tag I) : Result (Tag I) :=
  ⟨⟨x.bits ∪ y.bits,earlier x.low y.low⟩,
    fields 4+2*test1+test1+produce 2+produce 2+callWith 2+
    H.card*(readNode 2+2*fetch1+test1+store1+pass1)⟩

theorem union_ok (H U V : Finset I) :
    (union H (project H U) (project H V)).value = project H (U∪V) := by
  simp [union,project,lower_union,inter_union_distrib_left]

def group (H : Finset I) (p : I → I) (k : I) : Result (Tag I) :=
  ⟨⟨fiber H p k,some (p k)⟩,fetch1+produce 2+produce 2+callWith 2+
    H.card*(readNode 2+fetch1+test1+store1+pass1)⟩

theorem group_ok (g : Scheme T H φ A) (m : k ∈ H) :
    (group H (view H φ) k).value = project H (fiber T φ k) := by
  unfold group project
  rw [lower_fiber g (g.later m),visible m]
  simp only [Tag.mk.injEq,and_true]
  ext i
  rw [in_fiber,mem_inter,in_fiber]
  by_cases p : i ∈ H
  · simp [p,g.later p,visible m,visible p]
  simp [p]

def update (H : Finset I) (p : I → I) (v : Tag I) : Result (I → I) :=
  ⟨(fun i => if i ∈ v.bits then v.low.getD i else p i),fields 2+callWith 3+produce 1+
    H.card*(readNode 2+fetch1+test1+readNode 2+fetch1+store1+pass1)⟩

theorem update_ok (H U : Finset I) (φ : I → I) :
    (update H (view H φ) (project H U)).value = view H (repaint U φ) := by
  funext i
  simp only [update,view,project,assign,repaint,mem_inter]
  split_ifs <;> grind

end Tag

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

