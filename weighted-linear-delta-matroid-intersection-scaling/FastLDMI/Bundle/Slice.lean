import FastLDMI.Polar.Opposite

/-!
# Coordinates of disjoint children of a node

Fibers may be empty. The partition is fixed throughout each argument.
-/
open Matrix Finset Sum
open scoped Matrix
namespace FastLDMI.Polar
abbrev Part {V I : Type} (g : V → I) (i : I) := {j : V // g j = i}

namespace Bundle
variable {V I K T : Type} (g : V → I) [Field K]

def atV (i : I) (x : V → T) : Part g i → T := x ∘ Subtype.val
def here (i : I) : H (Part g i) → H V := Sum.map Subtype.val Subtype.val
def atH (i : I) (x : H V → T) : H (Part g i) → T := x ∘ here g i

def joinV (a : ∀ i, Part g i → T) (j : V) := a (g j) ⟨j,rfl⟩
def joinH (a : ∀ i, H (Part g i) → T) : H V → T
  | inl j => a (g j) (inl ⟨j,rfl⟩)
  | inr j => a (g j) (inr ⟨j,rfl⟩)

@[simp] theorem atV_joinV (a : ∀ i, Part g i → T) (i : I) :
    atV g i (joinV g a) = a i := by
  funext ⟨j,e⟩
  subst i; rfl

@[simp] theorem atH_joinH (a : ∀ i, H (Part g i) → T) (i : I) :
    atH g i (joinH g a) = a i := by
  funext u; cases u <;> rename_i t <;> obtain ⟨j,e⟩ := t <;> subst i <;> rfl

theorem eqV {x y : V → T} (h : ∀ i, atV g i x = atV g i y) : x = y :=
  funext fun j => congrFun (h (g j)) ⟨j,rfl⟩

theorem eqH {x y : H V → T} (h : ∀ i, atH g i x = atH g i y) : x = y := by
  funext t
  cases t with
  | inl j => exact congrFun (h (g j)) (.inl ⟨j,rfl⟩)
  | inr j => exact congrFun (h (g j)) (.inr ⟨j,rfl⟩)

@[simp] theorem atV_zero (i : I) : atV g i (0 : V → K) = 0 := rfl
@[simp] theorem atH_zero (i : I) : atH g i (0 : H V → K) = 0 := rfl

variable [DecidableEq I]
def loneV (i : I) (x : Part g i → K) : V → K :=
  fun j => if e : g j = i then x ⟨j,e⟩ else 0

def loneH (i : I) (x : H (Part g i) → K) : H V → K :=
  joinH g (fun k => if e : k = i then e.symm ▸ x else 0)

@[simp] theorem atV_lone (i : I) (x : Part g i → K) :
    atV g i (loneV g i x) = x := by
  funext ⟨j,e⟩; subst i; simp [atV,loneV]

@[simp] theorem atH_lone (i : I) (x : H (Part g i) → K) :
    atH g i (loneH g i x) = x := by simp [loneH]

theorem atV_lone_ne {i j : I} (e : j ≠ i) (x : Part g i → K) :
    atV g j (loneV g i x) = 0 := by
  funext ⟨k,f⟩; simp [atV,loneV,f,e]

theorem atH_lone_ne {i j : I} (e : j ≠ i) (x : H (Part g i) → K) :
    atH g j (loneH g i x) = 0 := by simp [loneH,e]

variable [Fintype V] [Fintype I]

theorem sum [AddCommMonoid T] (x : V → T) :
    ∑ j, x j = ∑ i, ∑ j, atV g i x j := by
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv g) x,Fintype.sum_sigma]
  rfl

theorem dot_lone (i : I) (x : Part g i → K) (y : V → K) :
    loneV g i x ⬝ᵥ y = x ⬝ᵥ atV g i y := by
  rw [dotProduct,sum g,sum_eq_single i]
  · change atV g i (loneV g i x) ⬝ᵥ atV g i y = _
    rw [atV_lone]
  · intro j _ e
    change atV g j (loneV g i x) ⬝ᵥ atV g j y = _
    rw [atV_lone_ne g e,zero_dotProduct]
  · simp

theorem energy_sum (x : H V → K) :
    energy x = ∑ i, energy (atH g i x) := sum g _

theorem polar_sum (x y : H V → K) :
    polar x y = ∑ i, polar (atH g i x) (atH g i y) := by
  simp only [polar,energy_sum g,sum_sub_distrib]; rfl

variable [DecidableEq V]

def cut (i : I) (J : Finset V) := univ.filter fun x : Part g i => x.1 ∈ J

omit [Fintype I] in
@[simp] theorem mem_cut {i : I} {x : Part g i} {J : Finset V} :
    x ∈ cut g i J ↔ x.1 ∈ J := by simp [cut]

omit [Fintype I] in
theorem cut_top (i : I) (J : Finset V) (x : H V → K) :
    top (cut g i J) (atH g i x) = atV g i (top J x) := by
  ext j; by_cases e : j.1 ∈ J <;> simp [top,spot,e,atV,atH,here]

omit [Fintype I] in
theorem cut_bot (i : I) (J : Finset V) (x : H V → K) :
    bot (cut g i J) (atH g i x) = atV g i (bot J x) := by
  ext j; by_cases e : j.1 ∈ J <;> simp [bot,other,spot,e,atV,atH,here]

omit [Fintype I] in
theorem cut_scale (i : I) (J : Finset V) (q : V → ℤ) :
    scale (atV g i q) (cut g i J) = atV g i (scale q J) := by
  ext j; by_cases e : j.1 ∈ J <;> simp [scale,spot,price,e,atV]

theorem score_sum (q : V → ℤ) (J : Finset V) :
    score q J = ∑ i, score (atV g i q) (cut g i J) := by
  simp only [score,cut_scale]
  exact sum g _

theorem card_sum (J : Finset V) : J.card = ∑ i, (cut g i J).card := by
  have d (s : Finset V) : s.card = ∑ j : V, if j ∈ s then 1 else 0 := by
    rw [← sum_filter]; simp
  rw [d,sum g]
  simp [atV,cut]

end Bundle
end FastLDMI.Polar
