import FastLDMI.Blocking.Pipe.Tree.Project

/-! Determinism includes all forecast charges. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

theorem Project.same (h : Project axis g B k quota acc y f t)
    (v : Project axis g B k quota acc y f₁ j) : f = f₁ ∧ t = j := by
  generalize e : y = y₂ at v
  induction h generalizing y₂ f₁ j with
  | nil =>
    cases v <;> simp at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨rfl,rfl⟩
  | halt z =>
    cases v <;> simp at e
    all_goals obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := e
    all_goals first | contradiction | exact ⟨rfl,rfl⟩
  | grow u d a _ ih =>
    cases v with
    | nil => simp at e
    | halt => simp at e;obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := e;contradiction
    | leaf => simp at e;obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := e;omega
    | grow _ _ q h =>
      simp at e;obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := a.same q
      obtain ⟨rfl,rfl⟩ := ih _ rfl h
      exact ⟨rfl,rfl⟩
  | leaf u d a _ ih =>
    cases v with
    | nil => simp at e
    | halt => simp at e;obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := e;contradiction
    | grow => simp at e;obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := e;omega
    | leaf _ _ q h =>
      simp at e;obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := e
      obtain ⟨rfl,rfl⟩ := show _ = _ ∧ _ = _ from (List.cons.inj (a.symm.trans q)).imp_right
        List.singleton_inj.mp
      obtain ⟨rfl,rfl⟩ := ih _ rfl h
      exact ⟨rfl,rfl⟩

end
end FastLDMI.Blocking.Tree
