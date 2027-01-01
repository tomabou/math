import FastLDMI.Blocking.Pipe.Union
import FastLDMI.Arms.Restore.Dimension

/-! A rank-one interface remains rank-one after deleting any
balanced number of its own row and column positions.  An additional
pivot at this interface makes its remaining external rank zero. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

open Arms Arms.Restore


def channel (p : I → K) (A : I → I → K) (M : Finset I) :
    Option (↥M) → I → K
  | none => p
  | some i => A i

def Complete (T M : Finset I) (x : I → K) (A : I → I → K) :=
  ∀ f : I → K, ∀ z : K, ∃ w,
    Supp T w ∧ (∀ i ∈ M, w ⬝ᵥ A i = f i) ∧ w ⬝ᵥ x = z

theorem Complete.surj (a : Complete T M x A) :
    Function.Surjective (sectionMap T (channel x A M)) := by
  intro f
  let g (i : I) := if p : i ∈ M then f (.some ⟨i,p⟩) else 0
  obtain ⟨w,h,m,e⟩ := a g (f none)
  refine ⟨w,funext fun i => ?_⟩
  change channel x A M i ⬝ᵥ piece T w = _
  rw [piece_eq h,dotProduct_comm]
  cases i with
  | none => exact e
  | some i =>
    rw [channel,m i i.property]
    simp [g,i.property]

theorem Along.silent (a : Along (L \ U) p x)
    (h : Supp L w) (v : ∀ i ∈ U, w i = 0) (e : w ⬝ᵥ p = 0) :
    w ⬝ᵥ x = 0 := by
  have t : Supp (L \ U) w := by
    intro i n
    by_cases m : i ∈ U
    · exact v i m
    exact h _ (fun z => n (mem_sdiff.mpr ⟨z,m⟩))
  obtain ⟨c,k⟩ := a
  rw [support_dot t (w:=c • p) k,dotProduct_smul,e,smul_zero]

def chart (L U P : Finset I) := (L \ U) ∪ P

omit [Fintype I] in
theorem chart.sub (m : P ⊆ L) : chart L U P ⊆ L :=
  union_subset sdiff_subset m

omit [Fintype I] in
theorem chart.use (m : Supp (chart L U P) w) (a : ∀ i ∈ P ∩ U, w i = 0) :
    ∀ i ∈ U, w i = 0 := by
  intro i b
  by_cases e : i ∈ P
  · exact a _ (mem_inter.mpr ⟨e,b⟩)
  exact m _ (by simp [chart,e,b])

theorem Dye.span (a : Dye A S L U p) (t : P ⊆ L)
    (r : Along (L \ U) p x) (e : Complete (chart L U P) (P ∩ U) x A)
    (s : Supp (chart L U P) w) (k : ∀ i ∈ P ∩ U, w ⬝ᵥ A i = 0)
    (q : w ⬝ᵥ x = 0) :
    (∀ i ∈ U, w i = 0) ∧ ∀ y, Along (L \ U) p y → w ⬝ᵥ y = 0 := by
  let V := fun (i : I) => Star.unitVec K i
  have o := exact_null (x:=w) (sectionMap (chart L U P) (channel p V (P ∩ U))) _ rfl e.surj
  have j (u : I → K) (g : sectionMap (chart L U P) (channel p V (P ∩ U)) u = 0) :
      ∀ z, Along (L \ U) p z → piece (chart L U P) u ⬝ᵥ z = 0 := by
    have v := piece_supp (chart L U P) u
    intro z c
    refine c.silent (v.mono (chart.sub t)) (chart.use v ?_) ?_
    · intro i m
      exact (Star.unit_dot _ _).symm.trans (congrFun g (.some ⟨i,m⟩))
    rw [dotProduct_comm]
    exact congrFun g none
  have b := o (fun u g => funext fun i => by
    change channel x A _ i ⬝ᵥ piece _ u = 0
    rw [dotProduct_comm]
    cases i with
    | none => exact j u g x r
    | some i => exact j u g _ (a.one _ (mem_inter.mp i.property).2))
    (funext fun i => by
      change channel x A _ i ⬝ᵥ piece _ w = 0
      rw [piece_eq s,dotProduct_comm]
      cases i with
      | none => exact q
      | some i => exact k _ i.property)
  refine ⟨chart.use s ?_,fun y m => by simpa only [piece_eq s] using j w b y m⟩
  intro i m
  have v := congrFun b (.some ⟨i,m⟩)
  simpa [sectionMap,channel,V,piece_eq s] using v

end
end FastLDMI.Blocking.Route.Pipe
