import FastLDMI.Blocking.Route.Source

/-! Resolving the two source positions of a feasible comparison.
The extra positions are kept in the index type but removed from the
mask passed to the two-column test. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}

variable {M : I → Col I K} {c e : Col I K}

def hide (S : Finset I) (x : I → K) (j : I) := if j ∈ S then 0 else x j

def pack (S : Finset I) (s t : I) (x : I → K) : Col I K := ⟨x s,x t,hide S x⟩

def combine (s t : I) (x : Col I K) :=
  x.f • LDMI.basis s + x.e • LDMI.basis t + x.r

variable {u : Col I K}

omit [Fintype I] in
theorem hide_supp (h : Supp P x) : Supp (P \ S) (hide S x) := by
  intro i n
  by_cases u : i ∈ S
  · exact if_pos u
  exact (if_neg u).trans (h i (fun b => n (mem_sdiff.mpr ⟨b,u⟩)))

omit [Fintype I] in
theorem combine_supp (h : Supp (P \ S) u.r) (a : s ∈ P) (b : t ∈ P) :
    Supp P (combine s t u) := by
  intro i n
  have k : i ∉ P \ S := fun z => n (mem_sdiff.mp z).1
  have y : i ≠ s := fun v => n (v.symm ▸ a)
  have z : i ≠ t := fun v => n (v.symm ▸ b)
  simp [combine,LDMI.basis,y,z,h _ k]

theorem combine_dot (h : Supp (P \ S) u.r) (s t : I) (x : I → K) :
    combine s t u ⬝ᵥ x = u.eval (pack S s t x) := by
  have a : u.r ⬝ᵥ x = u.r ⬝ᵥ hide S x := by
    apply sum_congr rfl
    intro i _
    by_cases k : i ∈ S
    · have n : i ∉ P \ S := fun v => (mem_sdiff.mp v).2 k
      simp [h _ n]
    simp [hide,k]
  rw [combine,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,a]
  simp [Col.eval,pack,LDMI.basis,dotProduct]

omit [Fintype I] in
theorem combine_unpack (h : Supp P x) (e : P ∩ S = {s,t}) (n : s ≠ t) :
    combine s t (pack S s t x) = x := by
  have ms := (mem_inter.mp (e.symm ▸ (mem_insert_self s {t}) : s ∈ P ∩ S)).2
  have mt := (mem_inter.mp (show t ∈ P ∩ S by simp [e])).2
  funext i
  by_cases k : i=s
  · subst i;simp [combine,pack,LDMI.basis,n,hide,ms]
  by_cases v : i=t
  · subst i;simp [combine,pack,LDMI.basis,n.symm,hide,mt]
  by_cases m : i∈S
  · have y : i ∉ P := fun q => by
      have c := mem_inter.mpr ⟨q,m⟩;simp [e,k,v] at c
    simp [combine,pack,LDMI.basis,k,v,hide,m,h _ y]
  simp [combine,pack,LDMI.basis,k,v,hide,m]

omit [Fintype I] in
theorem unpack_combine (h : Supp (P \ S) u.r) (a : s ∈ S) (b : t ∈ S) (n : s ≠ t) :
    pack S s t (combine s t u) = u := by
  apply Col.ext
  · simp [combine,pack,LDMI.basis,n,h _ (show s ∉ P \ S by simp [a])]
  · simp [combine,pack,LDMI.basis,n.symm,h _ (show t ∉ P \ S by simp [b])]
  funext i
  by_cases k : i ∈ S
  · simp [pack,hide,k,h _ (show i ∉ P \ S by simp [k])]
  have y : i ≠ s := fun e => k (e.symm ▸ a)
  have z : i ≠ t := fun e => k (e.symm ▸ b)
  simp [combine,pack,hide,k,LDMI.basis,y,z]

theorem Works.two (h : Works A S P x y) (e : P ∩ S = {s,t}) (n : s ≠ t) :
    Two (fun i => pack S s t (A i)) (P \ S) (pack S s t x) (pack S s t y) := by
  have a : s ∈ P ∩ S := by simp [e]
  have b : t ∈ P ∩ S := by simp [e]
  intro u g hx hy
  have w : combine s t u = 0 :=
    funext (h.2 _ (combine_supp g.1 (mem_inter.mp a).1 (mem_inter.mp b).1)
      (fun i m => (combine_dot g.1 s t _).trans (g.2 _ m))
      ((combine_dot g.1 s t _).trans hx) ((combine_dot g.1 s t _).trans hy))
  have k := unpack_combine g.1 (mem_inter.mp a).2 (mem_inter.mp b).2 n
  rw [← k,w]
  refine Col.ext rfl rfl ?_
  change hide S (0 : I → K) = 0
  funext i;simp [hide]

theorem of_two (e : P ∩ S = {s,t}) (n : s ≠ t)
    (h : Two (fun i => pack S s t (A i)) (P \ S) (pack S s t x) (pack S s t y)) :
    Works A S P x y := by
  refine ⟨by simp [e,n],?_⟩
  intro u p g hx hy
  have k : Supp (P \ S) (pack S s t u).r := hide_supp p
  have eq (v : I → K) : (pack S s t u).eval (pack S s t v) = u ⬝ᵥ v :=
    (combine_dot k s t v).symm.trans (by rw [combine_unpack p e n])
  have z := h _ ⟨k,fun i m => (eq _).trans (g _ m)⟩
    ((eq _).trans hx) ((eq _).trans hy)
  have l := combine_unpack p e n
  rw [z] at l
  intro i
  rw [← l]
  change ((0:K) • (LDMI.basis s : I → K) + (0:K) • (LDMI.basis t : I → K) + (0:I → K)) i = 0
  simp

end
end FastLDMI.Blocking.Route
