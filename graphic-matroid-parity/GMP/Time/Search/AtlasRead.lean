import GMP.Time.Search.AtlasMonotone

/-!
# Reading all marked ranks in constant work
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

abbrev Point := (Store × Shape) × ℕ
abbrev Query := (Store × Shape) × Four

def probe (z : Point) := punctured z.1.1 z.1.2 z.2
def digit (z : Point) :=
  branch (probe z) (fun _ => ret 1) (fun _ => ret 0)

def observe (z : Query) : Run Four :=
  Cost.bind (digit (z.1,z.2.1)) fun a =>
  Cost.bind (digit (z.1,z.2.2.1)) fun b =>
  Cost.bind (digit (z.1,z.2.2.2.1)) fun c =>
  Cost.bind (digit (z.1,z.2.2.2.2)) fun d =>
  ret (a,b,c,d)

def owner (x : Four) : Run ℕ :=
  branch (Cost.eq x.1 1) (fun _ => ret 0) fun _ =>
  branch (Cost.eq x.2.1 1) (fun _ => ret 1) fun _ =>
  branch (Cost.eq x.2.2.1 1) (fun _ => ret 2) (fun _ => ret 3)

def summarize (x : Four) : Run Cliff.Score :=
  Cost.bind (Cost.add x.1 x.2.1) fun a =>
  Cost.bind (Cost.add a x.2.2.1) fun b =>
  Cost.bind (Cost.add b x.2.2.2) fun c =>
  Cost.bind (owner x) fun d =>
  ret (c,d)

theorem probe_expr : Expr Bit probe := exprPunctured
theorem digit_expr : Expr Bit digit := by certify_cost [probe_expr]
theorem observe_expr : Expr Bit observe := by certify_cost [digit_expr]
theorem owner_expr : Expr Bit owner := by certify_cost
theorem summarize_expr : Expr Bit summarize := by certify_cost [owner_expr]

theorem digit_spec (s : Store) (r : Shape) (e : ℕ) :
    ∃ d, digit ((s,r),e) = (Parcel.bit s r e,d) ∧ d ≤ 20 := by
  have bound := (punctured_spec s e r e le_rfl).2
  cases y : (punctured s r e).1 <;>
    exact ⟨(punctured s r e).2+0+1,by simp [digit,probe,branch,Parcel.bit,y,ret],by omega⟩

theorem observe_spec (s : Store) (r : Shape) (a : Four) :
    ∃ d, observe ((s,r),a) = (mapFour (Parcel.bit s r) a,d) ∧ d ≤ 84 := by
  obtain ⟨u,q,h⟩ := digit_spec s r a.1
  obtain ⟨v,w,f⟩ := digit_spec s r a.2.1
  obtain ⟨x,y,l⟩ := digit_spec s r a.2.2.1
  obtain ⟨z,g,t⟩ := digit_spec s r a.2.2.2
  refine ⟨u+(v+(x+(z+0+1)+1)+1)+1,?_,by omega⟩
  simp only [observe,Cost.bind,q,w,y,g,ret,mapFour]

theorem summarize_spec (x : Four) :
    ∃ d, summarize x = ((total x,least x),d) ∧ d ≤ 13 := by
  have h : ∃ j, owner x = (least x,j) ∧ j ≤ 6 := by
    unfold owner least branch Cost.eq ret
    simp only [decide_eq_true_eq]
    split_ifs <;> exact ⟨_,rfl,by simp⟩
  obtain ⟨y,q,h⟩ := h
  refine ⟨1+(1+(1+(y+0+1)+1)+1)+1,?_,by omega⟩
  simp only [summarize,Cost.bind,Cost.add,q,ret,total]

end GMP.Search.Atlas

