import FastLDMI.Blocking.Pipe.Tree.Allowance

/-! Propagation through one paid pop. -/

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

theorem Pace.empty (a : ¬proceed quota acc X.size) (ll : List (Group N K)) (b : ℕ)
    (z₀ : Physical N K) :
    Pace quota acc (ll++[X]) b (.empty ⟨ll++[X],b,z₀⟩) := by
  simp only [proceed,not_or,not_and] at a
  refine ⟨fun _ => Nat.add_le_add_left (le_max_left ..) _,by simp [Forecast.claims,Forecast.empty],
    ?_,fun e => False.elim (a.1 e)⟩
  simp only [Forecast.empty,credit_last]
  split
  · right;omega
  exact .inl rfl

theorem Pace.nil (b quota acc : ℕ) (z₀ : Physical N K) :
    Pace quota acc [] b (.empty ⟨[],b,z₀⟩) :=
  ⟨fun _ => Nat.add_le_add_left (le_max_left ..) _,by simp [Forecast.claims,Forecast.empty],
    .inl rfl,fun _ n => absurd rfl n⟩

theorem Pace.pop (a : proceed quota acc X.size)
    (h : Pace quota (acc+X.size) rr (b+X.size) f)
    (e : b+X.size ≤ f.finish.date)
    (v : f₁.finish = f.finish)
    (w : ∀ r ∈ f₁.claims, r ∈ f.claims ∨ (r.tag.date = b ∧ X.size = 2)) :
    Pace quota acc (ll++[X]) b f₁ := by
  have x : 0 < X.size := Nat.succ_pos _
  have y := h.throttle (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · rw [v];unfold proceed at a;omega
  · intro r m
    rw [v]
    rcases w r m with n|⟨l,g⟩
    · exact h.limit _ n
    unfold proceed at a
    omega
  · rw [v]
    have u := h.halt
    omega
  · intro i _
    rw [v,credit_last]
    split <;> omega

end
end FastLDMI.Blocking.Tree
