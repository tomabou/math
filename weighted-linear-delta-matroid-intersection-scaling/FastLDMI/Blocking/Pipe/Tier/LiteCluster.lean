import FastLDMI.Blocking.Pipe.Tier.LiteTags

/-! The transient stamp buffer is reused once its touched addresses have been cleared. Computing a cluster does not scan an entire large class. -/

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

namespace Tag

def expand (o : Arms.Dag.Order I) (H : Finset I) (p : I → I) (U : Finset I) :
    Result (Tag I) :=
  let z := stamp p U (entries o H)
  let b := H.filter (fun i => p i ∈ z.1)
  let mark := readNode 2+fetch1+test1+fetch1+store1+2*test1+produce 2+pass1
  let gather := readNode 2+2*fetch1+store1+pass1
  let undo := readNode 2+fetch1+store1+pass1
  ⟨⟨b,z.2⟩,3*callWith 3+fields 2+produce 2+H.card*(mark+gather+undo)⟩

theorem view_image (h : U ⊆ H) (φ : I → I) :
    U.image (view H φ) = U.image φ :=
  image_congr fun _ v => visible (h v) _

theorem expand_ok (o : Arms.Dag.Order I) (g : Scheme T H φ A) (h : U ⊆ H) :
    (expand o H (view H φ) U).value = project H (cluster T φ U) := by
  simp only [expand,stamp_eq,entries_set,inter_eq_right.mpr h,view_image h,project,
    lower_cluster g (h.trans g.later),Tag.mk.injEq,and_true]
  ext i
  rw [mem_filter,mem_inter,in_cluster]
  by_cases p : i ∈ H
  · simp [p,g.later p,visible p]
  simp [p]

def cover (o : Arms.Dag.Order I) (H : Finset I) (p : I → I) (U : Finset I) :
    Result (I → I) :=
  let v := expand o H p U
  let z := update H p v.value
  ⟨z.value,callWith 4+v.cost+callWith 3+z.cost+produce 1⟩

theorem cover_ok (o : Arms.Dag.Order I) (g : Scheme T H φ A) (h : U ⊆ H) :
    (cover o H (view H φ) U).value = view H (over T φ U) := by
  simp only [cover,expand_ok o g h,update_ok,over]

theorem union_cost (H : Finset I) (u v : Tag I) :
    (union H u v).cost ≤ 32*(H.card+1) := by simp only [union];scalar_charges

theorem group_cost (H : Finset I) (φ : I → I) (i : I) :
    (group H φ i).cost ≤ 32*(H.card+1) := by simp only [group];scalar_charges

theorem update_cost (H : Finset I) (φ : I → I) (u : Tag I) :
    (update H φ u).cost ≤ 32*(H.card+1) := by simp only [update];scalar_charges

theorem expand_cost (o : Arms.Dag.Order I) (H : Finset I) (φ : I → I) (U : Finset I) :
    (expand o H φ U).cost ≤ 64*(H.card+1) := by simp only [expand];scalar_charges

theorem cover_cost (o : Arms.Dag.Order I) (H : Finset I) (φ : I → I) (U : Finset I) :
    (cover o H φ U).cost ≤ 128*(H.card+1) := by simp only [cover,expand,update];scalar_charges

end Tag

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

