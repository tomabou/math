import FastLDMI.Blocking.Route.Source

/-! Dual rows of a rectangular pivot.
The rows at unused positions are the Schur row operations on every
additional column. The rows at chosen nonsources are auxiliary inverse
rows used only in the proof of the exchange rule. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}


structure Dual (A : I → I → K) (S P : Finset I) (x y : I → K)
    (D : I → I → K) : Prop where
  off : ∀ i j, j ∉ P → D i j = if i = j then 1 else 0
  via : ∀ i j, j ∈ P \ S → D i ⬝ᵥ A j = if i = j then 1 else 0
  left : ∀ i, D i ⬝ᵥ x = 0
  right : ∀ i, D i ⬝ᵥ y = 0

theorem Works.dual (o : Tri A) (h : Works A S P x y) :
    ∃ D, Dual A S P x y D := by
  let v (i j : I) : K := if i=j then 1 else 0
  obtain ⟨f,r⟩ := Classical.axiomOfChoice (fun i : I =>
    h.solve o (fun j => v i ⬝ᵥ A j - v i j) (v i ⬝ᵥ x) (v i ⬝ᵥ y))
  refine ⟨fun i => v i - f i,?_,?_,?_,?_⟩
  · intro i j n
    rw [Pi.sub_apply,(r i).1 j n,sub_zero]
  · intro i j n
    rw [sub_dotProduct, (r i).2.1 j n,sub_sub_cancel]
  · intro i
    rw [sub_dotProduct, (r i).2.2.1,sub_self]
  intro i
  rw [sub_dotProduct, (r i).2.2.2,sub_self]

theorem Dual.source (h : Dual A S P x y D) (v : Works A S P x y)
    (p : i ∈ P) (s : i ∈ S) : D i = 0 := by
  apply v.unique
  · intro j n
    rw [h.off i j n,if_neg (show i≠j from fun e => n (e ▸ p))]
    rfl
  · intro j n
    have e : i ≠ j := fun e => (mem_sdiff.mp n).2 (e ▸ s)
    rw [h.via i j n,if_neg e,zero_dotProduct]
  · rw [h.left,zero_dotProduct]
  rw [h.right,zero_dotProduct]

theorem Dual.support (h : Dual A S P x y D) (p : i ∈ P) :
    Supp P (D i) := by
  intro j n
  rw [h.off i j n,if_neg (show i≠j from fun e => n (e ▸ p))]

theorem Dual.predecessor (h : Dual A S P x y D) (o : Tri A) (p : i ∈ P \ S) :
    ∃ j ∈ P, j < i ∧ D i j ≠ 0 := by
  by_contra! e
  have q : D i ⬝ᵥ A i = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases b : j ∈ P
    · rcases lt_or_ge j i with u|u
      · exact mul_eq_zero_of_left (e j b u) _
      exact mul_eq_zero_of_right _ (o i j u)
    exact mul_eq_zero_of_left (h.support (mem_sdiff.mp p).1 j b) _
  simp [h.via _ _ p] at q

/-- Coordinates relative to the remaining coordinate vectors and the
chosen columns. The two chosen target coordinates are assumed zero. -/
def coeff (A : I → I → K) (S P : Finset I) (w : I → K) (i : I) : K :=
  if i ∈ P then if i ∈ S then 0 else w ⬝ᵥ A i else w i

def mix (D : I → I → K) (z : I → K) (i : I) := ∑ j, z j * D j i

omit [LinearOrder I] in
theorem mix_dot (D : I → I → K) (z v : I → K) :
    mix D z ⬝ᵥ v = ∑ j, z j * (D j ⬝ᵥ v) := by
  simp only [mix,dotProduct,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem Dual.decompose (h : Dual A S P x y D) (v : Works A S P x y)
    (u : w ⬝ᵥ x = 0) (t : w ⬝ᵥ y = 0) :
    mix D (coeff A S P w) = w := by
  apply v.unique
  · intro j n
    simp [mix,h.off _ _ n,coeff,n]
  · intro j n
    obtain ⟨m,e⟩ := mem_sdiff.mp n
    simp [mix_dot,h.via _ _ n,coeff,m,e]
  · simp [mix_dot,h.left,u]
  simp [mix_dot,h.right,t]

end
end FastLDMI.Blocking.Route
