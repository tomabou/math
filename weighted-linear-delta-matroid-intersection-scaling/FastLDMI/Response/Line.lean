import FastLDMI.Response.Local

/-! # Zero extension of the one-dimensional local kernel -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Response
open Polar Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D C : Finset V} {A L M : Matrix V V K} {f : V → K} {x y : Stripe V K}
  {P : Input V K} {s : Event V K}

def pad (C : Finset V) (z : C → K) (i : V) := if h : i ∈ C then z ⟨i,h⟩ else 0

omit [Fintype V] in
theorem unpad (C : Finset V) (z : C → K) :
    pad C z ∘ (Subtype.val : C → V) = z := by ext i; simp [pad]

theorem global_line
    (l : BorderedLine (A.submatrix (Subtype.val : C → V) (Subtype.val : C → V))
      (partOf (Subtype.val : C → V) D) (f ∘ Subtype.val)) : BorderedLine A (C ∩ D) f := by
  obtain ⟨z,a,b,n,t⟩ := l
  let r : Lists C (Subtype.val : C → V) := Span.subtype _
  have u : Supp (C ∩ D) (pad C z) := by
    intro i v
    by_cases h : i ∈ C
    · rw [pad,dif_pos h]
      exact b.supp _ (fun w => v (mem_inter.mpr ⟨h,partOf_mem.mp w⟩))
    exact dif_neg h
  refine ⟨pad C z,a,⟨u,?_,?_⟩,?_,?_⟩
  · intro i h
    let j : C := ⟨i,(mem_inter.mp h).1⟩
    have e := r.image u A j
    rw [unpad] at e
    exact (congrArg (· + a*f i) e.symm).trans (b.eq j (partOf_mem.mpr (mem_inter.mp h).2))
  · rw [← r.dot u,unpad]; exact b.last
  · refine n.imp (fun p g => p ?_) id
    rw [← unpad C z,g]; rfl
  intro w d h
  obtain ⟨c,e,v⟩ := t _ _ (r.local_border h)
  refine ⟨c,funext fun i => ?_,v⟩
  by_cases y : i ∈ C
  · simp only [Pi.smul_apply,pad,dif_pos y]
    exact congrFun e ⟨i,y⟩
  rw [h.supp _ (fun v => y (mem_inter.mp v).1),Pi.smul_apply,pad,dif_neg y,smul_zero]

theorem equation {U : Type} [Fintype U] [DecidableEq U] {e : U → V} {i : U}
    (p : Alt P.mat) (h : Step P D x L s y M) (w : Lists s.scope e) (k : e i = s.hub) :
    BorderedLine (P.mat.submatrix e e) (partOf e D) (M.submatrix e e i) := by
  have r : Span (fun j => y.m j = s.hub) e := w.change (h.scope)
  cases h with
  | branch o =>
    exact (o.branch.attains r k (o.top r)).bordered rfl (o.branch.face.unit r)
      (skew_sub p _)

theorem ready (p : Alt P.mat) (h : Step P D x L s y M) :
    BorderedLine P.mat (s.scope ∩ D) (M s.hub) := by
  apply global_line
  exact equation p h (Span.subtype _) (i:=⟨s.hub,h.hub⟩) rfl

end
end FastLDMI.Response
