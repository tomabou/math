import FastLDMI.DTree.Exchange

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # The test sent to a child -/

def arm (T : Type) (j : I) : Axes T I := inr (inr j)
def hub (T : Type) (j : I) : Axes T I := inr (inl j)

variable {v w : Signals g K} {j : I}

def question (a : Heads g) (v : Signals g K) (E : Matrix T T K) (F : Matrix T V K)
    (B : Matrix V V K) (j : I) (y : Axes T I → K) : Part g j → K :=
  fun i => (fun x => Channel.pair a E F B (.arm j (Star.unitVec K i))
    (Channel.liftSignal v x)) ⬝ᵥ y

def test (a : Heads g) (v : Signals g K) (E : Matrix T T K) (F : Matrix T V K)
    (B : Matrix V V K) (j : I) :=
  question a v E F B j (((table a v E F B)⁻¹).col (arm T j))

omit [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype I]
    [DecidableEq I] [Field K] in
theorem channel_eq {i : Axes T I} (e : ∀ k ≠ j, v k = w k) (m : i ≠ arm T j) :
    Channel.liftSignal v i = Channel.liftSignal w i := by
  rcases i with _|(_|i)
  · rfl
  · rfl
  rw [Channel.liftSignal,Channel.liftSignal,e _ (fun h => by subst i; exact m rfl)]

omit [DecidableEq T] in
theorem ask {y : Axes T I → K} (d : y (arm T j) = 0)
    (e : ∀ k ≠ j, v k = w k) (t : Alt E) (b : Alt B) :
    table a w E F B (arm T j) ⬝ᵥ y = question a v E F B j y ⬝ᵥ w j := by
  have p := Channel.alt a t b F
  simp only [question,dotProduct,sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i x =>
    Channel.pair a E F B (.arm j (Star.unitVec K i)) (Channel.liftSignal v x) * y x * w j i)]
  refine sum_congr rfl fun x _ => ?_
  by_cases m : x = arm T j
  · subst x; simp [d]
  rw [Channel.table_pair,← channel_eq e m]
  change Channel.pair a E F B (.arm j (w j)) _ * _ = _
  rw [p.skew,Channel.linear,dotProduct,← sum_neg_distrib,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [p.skew (Channel.liftSignal v x)]
  ring

theorem update_iff (e : ∀ k ≠ j, v k = w k) (t : Alt E) (b : Alt B)
    (u : IsUnit (table a v E F B).det) :
    IsUnit (table a w E F B).det ↔ test a v E F B j ⬝ᵥ w j ≠ 0 := by
  have k : ∀ i q, i ≠ arm T j → q ≠ arm T j →
      table a v E F B i q = table a w E F B i q := by
    intro i q m n
    rw [Channel.table_pair,Channel.table_pair,channel_eq e m,channel_eq e n]
  rw [exchange (table_alt _ _ t b F) u (table_alt _ _ t b F) k,
    ask (show ((table a v E F B)⁻¹).col (arm T j) (arm T j) = 0 from
      (inv_alt (table_alt _ _ t b F) u).diag _) e t b]
  rfl

theorem test_hit (t : Alt E) (b : Alt B) (u : IsUnit (table a v E F B).det) (j : I) :
    test a v E F B j ⬝ᵥ v j ≠ 0 :=
  (update_iff (fun _ _ => rfl) t b u).mp u

theorem test_ne (t : Alt E) (b : Alt B) (u : IsUnit (table a v E F B).det) (j : I) :
    test a v E F B j ≠ 0 :=
  fun z => test_hit t b u j (by rw [z,zero_dotProduct])

end
end FastLDMI.DTree
