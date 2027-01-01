import FastLDMI.Arms.Dag.Optimal

/-! Testing arbitrary source pairs with the same two-source DAG algebra.
Each true source is an ordinary position preceding all other positions.
Only in this proof we put two formal entries `(1, ρ i)` at that column.
The execution never needs to find an injection into the input field. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}


/-- Columns are indexed first throughout this construction. -/
def Tri (A : I → I → K) := ∀ i j, i ≤ j → A i j = 0

def offer (x : I → K) : Col I K := ⟨0,0,x⟩

def tagged (S : Finset I) (A : I → I → K) (ρ : I → K) : I → Col I K :=
  fun i => if i ∈ S then ⟨1,ρ i,0⟩ else offer (A i)

def Works (A : I → I → K) (S P : Finset I) (x y : I → K) : Prop :=
  (P ∩ S).card = 2 ∧
  ∀ w, Supp P w → (∀ i ∈ P \ S, w ⬝ᵥ A i = 0) →
    w ⬝ᵥ x = 0 → w ⬝ᵥ y = 0 → ∀ i, w i = 0

def Best (A : I → I → K) (S L P : Finset I) (x y : I → K) : Prop :=
  P ⊆ L ∧ Works A S P x y ∧
    ∀ Q ⊆ L, Works A S Q x y → Beats P Q

def Selected (A : I → I → K) (S P : Finset I) (x y ρ : I → K) :=
  Two (tagged S A ρ) P (offer x) (offer y)

omit [Fintype I] in
theorem Tri.tagged (h : Tri A) (S : Finset I) (ρ : I → K) :
    Arms.Dag.Ordered (tagged S A ρ) := by
  intro i j hij
  by_cases hi : i ∈ S <;> simp [Route.tagged,hi,offer,h i j hij]

omit [LinearOrder I] in
@[simp] theorem eval_offer (u : Col I K) (x : I → K) :
    u.eval (offer x) = u.r ⬝ᵥ x := by simp [Col.eval,offer]

theorem eval_src (hi : i ∈ S) (u : Col I K) :
    u.eval (tagged S A ρ i) = u.f + u.e * ρ i := by
  simp [tagged,hi,Col.eval]

theorem eval_via (hi : i ∉ S) (u : Col I K) :
    u.eval (tagged S A ρ i) = u.r ⬝ᵥ A i := by
  simp [tagged,hi]

omit [Fintype I] [LinearOrder I] in
lemma separate (e : ρ s ≠ ρ t) {f a : K}
    (hs : f + a * ρ s = 0) (ht : f + a * ρ t = 0) : f = 0 ∧ a = 0 := by
  have z : a * (ρ s - ρ t) = 0 := by linear_combination hs-ht
  have ha := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr e)
  exact ⟨by simpa [ha] using hs,ha⟩

theorem Selected.distinct (h : Selected A S P x y ρ) :
    ∃ s ∈ P ∩ S, ∃ t ∈ P ∩ S, ρ s ≠ ρ t := by
  by_contra! k
  have f : ∃ c, ∀ i ∈ P ∩ S, ρ i = c := by
    by_cases n : (P ∩ S).Nonempty
    · obtain ⟨a,ha⟩ := n
      exact ⟨_,fun i hi => k _ hi _ ha⟩
    exact ⟨0, fun _ hi => (n ⟨_,hi⟩).elim⟩
  obtain ⟨c,e⟩ := f
  let u : Col I K := ⟨-c,1,0⟩
  have d : Through (tagged S A ρ) P u := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro i hi
    by_cases g : i ∈ S
    · rw [eval_src g,e _ (mem_inter.mpr ⟨hi,g⟩)]
      simp [u]
    rw [eval_via g];simp [u]
  have q := h u d (by simp [u]) (by simp [u])
  exact one_ne_zero (congrArg Col.e q)

theorem Selected.terms (o : Tri A) (h : Selected A S P x y ρ) :
    (P ∩ S).card = 2 := by
  obtain ⟨s,hs,t,ht,e⟩ := h.distinct
  have st : s ≠ t := fun k => e (congrArg ρ k)
  have eq : P ∩ S = {s,t} := by
    ext i
    rw [mem_insert,mem_singleton]
    refine ⟨fun hi => ?_,fun v => v.elim (fun a => a.symm ▸ hs) (fun a => a.symm ▸ ht)⟩
    by_contra! k
    obtain ⟨u,_,m,_,_⟩ := Two.solve (o.tagged S ρ) h (fun j => if i=j then 1 else 0) 0 0
    have r (j) (hj : j ∈ P ∩ S) := m j (mem_inter.mp hj).1
    have z := separate e (f:=u.f) (a:=u.e)
      (by rw [←eval_src (A:=A) (mem_inter.mp hs).2, r _ hs, if_neg k.1])
      (by rw [←eval_src (A:=A) (mem_inter.mp ht).2, r _ ht, if_neg k.2])
    have x := r i hi
    rw [eval_src (mem_inter.mp hi).2] at x
    simp [z] at x
  simp [eq,st]

theorem Selected.works (o : Tri A) (h : Selected A S P x y ρ) :
    Works A S P x y := by
  refine ⟨h.terms o,?_⟩
  intro w hw wh hx hy
  let u : Col I K := ⟨0,0,w⟩
  have d : Through (tagged S A ρ) P u := by
    refine ⟨hw,?_⟩
    intro i hi
    by_cases g : i ∈ S
    · rw [eval_src g];simp [u]
    rw [eval_via g]
    exact wh i (mem_sdiff.mpr ⟨hi,g⟩)
  have q := h u d (by simpa [u] using hx) (by simpa [u] using hy)
  exact fun i => congrArg (fun z => z.r i) q

end
end FastLDMI.Blocking.Route
