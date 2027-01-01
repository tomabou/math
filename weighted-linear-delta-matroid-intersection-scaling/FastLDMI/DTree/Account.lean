import FastLDMI.DTree.Execute

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Charging calls to the selected support and pending packets -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}

variable {z : Heads g} {ψ : R → V} {k : I}
variable {post : Post g K} {fee : Fee g K} {ask : Children g K} [DecidableEq K]
    {M : ℕ} {U : ℝ} {A : LDMI.Mat (Slots T I R) K}
    {u : Index I} {v : Index V} {o : Index (Axes T I)}


def Default (a : Heads g) (w : Finset I) (post : Post g K) (fee : Fee g K) :=
  ∀ i ∉ w, post i (dummy K a i) ∧ 0 ≤ fee i (dummy K a i)

def Empty (a : Heads g) (w : Finset I) (post : Post g K) :=
  ∀ i ∉ w, ∀ y, post i y → y.chosen = ∅ → ∀ x, y.ray x ≠ 0 → x = a i

omit [DecidableEq K] in
theorem Consequence.all (r : Consequence a z E F B (agenda j a z w) d post n x)
    (v : Default a w post fee) :
    (∀ i, post i (x.replies i)) ∧
    ∑ i ∈ agenda j a z w, fee i (x.replies i) ≤ ∑ i, fee i (x.replies i) := by
  have o (i : I) (e : i ∉ agenda j a z w) :
      post i (x.replies i) ∧ 0 ≤ fee i (x.replies i) := by
    rw [r.other _ e]
    have q : z i = a i := by by_contra h; exact e (by simp [agenda,h])
    rw [show dummy K z i = dummy K a i from by simp [dummy,q]]
    exact v i (fun s => e (by simp [agenda,s]))
  exact ⟨fun i => if e : i ∈ agenda j a z w then r.answer i e else (o i e).1,
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ p => (o i p).2)⟩

omit [DecidableEq K] in
theorem mass {x : Replies g K} (t : Alt E) (q : Alt B) (r : Best a z E F B)
    (m : Empty a w post) (s : ∀ i, post i (x i))
    (l : IsUnit (table a (signals x) E F B).det) (j : I) :
    (agenda j a z w).card ≤ (choices x).card + 2*w.card + 1 := by
  let d := (choices x).image g
  have y : Sparse a (signals x) (d ∪ w) := by
    intro i e
    have z : i ∉ w := fun h => e (mem_union_right _ h)
    refine m i z (x i) (s i) ?_
    apply eq_empty_iff_forall_notMem.mpr
    intro k h
    have a : k.val ∈ choices x := (mem_cut g (x:=k)).mp
      (by rw [choices,cut_paste]; exact h)
    exact e (mem_union_left _ (mem_image.mpr ⟨_,a,k.property⟩))
  have j₁ := r.process t q l y w
  have j₂ := card_union_le d w
  have j₃ : d.card ≤ (choices x).card := card_image_le
  have j₄ := card_insert_le j (active a z ∪ w)
  unfold agenda
  omega

def bill (U : ℝ) (n A M k : ℕ) :=
  U * ((30000*(n+1)*(A+n+1+M*(k+1)):ℕ):ℝ)

theorem apply_bill {n A M t l k u o : ℕ} {U : ℝ} (h : 1 ≤ U) (a : o ≤ n)
    (b : l ≤ M) (c : u ≤ k + 2*t + 1) :
    stageFee U n A M 2 u +
      ((100+44*A+(42+26*l)*o:ℕ):ℝ) ≤ bill U n A M (k+t) := by
  let z := 100+44*A+(42+26*l)*o
  have s : (z:ℝ) ≤ U*(z:ℝ) := le_mul_of_one_le_left (by positivity) h
  have x : 4000*(n+1)*(A+n+1+M*(2+u+1)) + z ≤
      30000*(n+1)*(A+n+1+M*((k+t)+1)) := by
    have j : M*u ≤ M*(k+2*t+1) := Nat.mul_le_mul_left M c
    have f := Nat.mul_le_mul_left n j
    unfold z
    nlinarith [Nat.mul_le_mul b a,Nat.zero_le (n*A),Nat.zero_le (M*k),Nat.zero_le (M*t),
      Nat.zero_le (n*M*t),Nat.zero_le (n*M*k),Nat.zero_le (n*M)]
  rw [stageFee,bill]
  refine (add_le_add le_rfl s).trans ?_
  rw [← mul_add,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr x) (zero_le_one.trans h)

end Online

end
end FastLDMI.DTree
