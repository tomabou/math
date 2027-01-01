import FastLDMI.DTree.Commit

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # One child call with an output-dependent fee -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}

abbrev Post (g : V → I) (K : Type) := ∀ i, Answer (Part g i) K → Prop
abbrev Fee (g : V → I) (K : Type) := ∀ i, Answer (Part g i) K → ℝ

def Pays (post : Post g K) (fee : Fee g K) (ask : Children g K) (i : I)
    (seed : Answer (Part g i) K) :=
  ∀ r : Part g i → K, r ≠ 0 → r ⬝ᵥ seed.ray ≠ 0 →
    let z := ask i r
    post i z.value ∧ r ⬝ᵥ z.value.ray ≠ 0 ∧ (z.cost:ℝ) ≤ fee i z.value


def localFee (n b k : ℕ) : ℕ := 600*(n+1)*(b+1+k)

variable {post : Post g K} {fee : Fee g K} {ask : Children g K} [DecidableEq K]

theorem Stage.step_ok (h : MM.Realizes g₀ ε S T' C D)
    (a₀ : Stage a E F B b d w c x) (o : Offered c j (p.lookup j))
    (t : Alt E) (q : Alt B) (k : j ∈ d) (n : j ∉ w)
    (r : Pays post fee ask j (x.replies j)) (m : b ≤ p.slots.len+1) :
    let u := step p g₀ b ask x j
    post j (u.value.replies j) ∧
    (∀ i, i ≠ j → u.value.replies i = x.replies i) ∧
    Stage a E F B b d (insert j w) (Slots.set c j (u.value.replies j).ray) u.value ∧
    ∃ f : ℕ, f*b+u.value.table.patches.length = x.table.patches.length+1 ∧
      (u.cost : ℝ)+18 ≤ fee j (u.value.replies j) + localFee p.slots.len b (p.rows j).len +
        f*refresh C D ε p.slots.len b := by
  let y := query p x j
  let z := ask j y.value
  have e : y.value = trial (p.lookup j) x.table.current := (query_spec p x j).1
  have v : y.value ≠ 0 := by rw [e]; exact a₀.active.nonzero o t q k n
  have old : y.value ⬝ᵥ (x.replies j).ray ≠ 0 := by
    rw [e]
    apply (a₀.active.accept o t q k n (signals x.replies j)).mpr
    rw [Function.update_eq_self]
    exact a₀.active.ready
  obtain ⟨p₀,b₀,r₀⟩ := r y.value v old
  rw [e] at b₀
  have y₀ : trial (p.lookup j) x.table.current ⬝ᵥ z.value.ray ≠ 0 := by
    unfold z
    rw [e]
    exact b₀
  obtain ⟨e₁,f,k₁,e₂⟩ := a₀.finish_ok h o t q k n z.value y₀
  intro u
  have l : u.value.replies = Function.update x.replies j z.value := rfl
  rw [l,Function.update_self]
  refine ⟨p₀,fun _ n => Function.update_of_ne n _ _,e₁,f,k₁,?_⟩
  have d₀ : y.cost+16+18+cash p.slots.len b (p.rows j).len ≤
      localFee p.slots.len b (p.rows j).len := by
    have g : y.cost ≤ _ := (query_spec p x j).2
    rw [cash,localFee]
    nlinarith [Nat.mul_le_mul_right (p.rows j).len m,
      Nat.mul_le_mul_right (p.rows j).len a₀.ready.short.le]
  have d₁ : ((y.cost+16+18+cash p.slots.len b (p.rows j).len:ℕ):ℝ) ≤
      (localFee p.slots.len b (p.rows j).len:ℝ) := by exact_mod_cast d₀
  change (z.cost:ℝ) ≤ fee j z.value at r₀
  change ((y.cost+z.cost+(finish p g₀ b x j z.value).cost+16:ℕ):ℝ)+18 ≤ _
  push_cast at d₁ ⊢
  linarith only [d₁,r₀,e₂]

end Online

end
end FastLDMI.DTree
