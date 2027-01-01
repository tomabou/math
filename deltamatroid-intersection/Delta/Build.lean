module

public import Delta.Program

/-! Scalar, array and finite-loop rules. All costs are derived from Plan. -/
@[expose] public section

namespace Delta
open View Finset
noncomputable section

variable {F X ι κ : Type*} [Field F] {Γ Δ : View X F}
variable {P Q : View X F → Prop} {n m : ℕ} {r : Rate}

namespace Plan

theorem batch (s : Finset ι) {P : ι → View X F → Prop} {cost : ι → ℕ}
    (mon : ∀ i Λ Θ, Λ ≤ Θ → P i Λ → P i Θ)
    (f : ∀ i ∈ s, Plan r Γ (cost i) (P i)) :
    Plan r Γ (∑ i ∈ s, cost i) fun Δ => ∀ i ∈ s, P i Δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact pure (by simp)
  | @insert a s ha ih =>
    rw [sum_insert ha]
    refine (f a (mem_insert_self _ _)).bind ?_
    intro Δ hΔ hp
    refine ((ih (fun i hi => f i (mem_insert_of_mem hi))).lift hΔ
      (fun _ _ h hx i hi => mon i _ _ h (hx i hi))).post ?_
    intro Θ h ht i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact mon _ _ _ h hp
    · exact ht i hi

theorem tab [Fintype ι] {P : ι → View X F → Prop} {cost : ι → ℕ}
    (mon : ∀ i Λ Θ, Λ ≤ Θ → P i Λ → P i Θ)
    (f : ∀ i, Plan r Γ (cost i) (P i)) :
    Plan r Γ (∑ i, cost i) fun Δ => ∀ i, P i Δ :=
  (batch univ mon (fun i _ => f i)).post fun _ _ h i => h i (mem_univ _)

theorem uniform [Fintype ι] {P : ι → View X F → Prop}
    (mon : ∀ i Λ Θ, Λ ≤ Θ → P i Λ → P i Θ) (f : ∀ i, Plan r Γ n (P i)) :
    Plan r Γ (Fintype.card ι * n) fun Δ => ∀ i, P i Δ := by
  simpa only [sum_const, card_univ, smul_eq_mul] using
    tab (cost := fun _ => n) mon f

theorem both (a : Plan r Γ n P) (b : Plan r Γ m Q)
    (p : ∀ Λ Θ, Λ ≤ Θ → P Λ → P Θ) (q : ∀ Λ Θ, Λ ≤ Θ → Q Λ → Q Θ) :
    Plan r Γ (n+m) fun Δ => P Δ ∧ Q Δ :=
  a.bind fun _ h hx => (b.lift h q).post fun _ e hy => ⟨p _ _ e hx, hy⟩

end Plan

abbrev Build (r : Rate) (Γ : View X F) (n : ℕ) (x : X → F) :=
  Plan r Γ n fun Δ => Δ.Has x

variable {x y : X → F}

theorem View.Has.build (h : Γ.Has x) : Build r Γ n x := Plan.pure h

theorem Build.congr (h : Build r Γ n x) (e : ∀ w, Γ.live w → x w = y w) :
    Build r Γ n y := h.post fun _ g hx => hx.congr fun w hw => e _ (g.1 w hw)

theorem basic (o : Op) (a : Γ.Has x) (b : Γ.Has y) :
    Build r Γ 1 (fun w => o.act (x w) (y w)) :=
  Plan.op (n := 0) o a b (Plan.done (pushed_has _ _))

theorem View.Has.plus (a : Γ.Has x) (b : Γ.Has y) :
    Build r Γ 1 (fun w => x w + y w) := basic .add a b

theorem View.Has.minus (a : Γ.Has x) (b : Γ.Has y) :
    Build r Γ 1 (fun w => x w - y w) := basic .sub a b

theorem View.Has.times (a : Γ.Has x) (b : Γ.Has y) :
    Build r Γ 1 (fun w => x w * y w) := basic .mul a b

theorem View.Has.ratio (a : Γ.Has x) (b : Γ.Has y) :
    Build r Γ 1 (fun w => x w / y w) := basic .div a b

theorem Build.join (o : Op) (a : Build r Γ n x) (b : Build r Γ m y) :
    Build r Γ (n+m+1) (fun w => o.act (x w) (y w)) :=
  (a.both b (fun _ _ h hx => hx.mono h) fun _ _ h hy => hy.mono h).bind
    fun _ _ h => basic o h.1 h.2

theorem Build.plus (a : Build r Γ n x) (b : Build r Γ m y) :
    Build r Γ (n+m+1) (fun w => x w + y w) := Build.join .add a b

theorem Build.minus (a : Build r Γ n x) (b : Build r Γ m y) :
    Build r Γ (n+m+1) (fun w => x w - y w) := Build.join .sub a b

theorem Build.ratio (a : Build r Γ n x) (b : Build r Γ m y) :
    Build r Γ (n+m+1) (fun w => x w / y w) := Build.join .div a b

theorem Build.sum (s : Finset ι) {f : ι → X → F}
    (h : ∀ i ∈ s, Build r Γ n (f i)) :
    Build r Γ (s.card * (n+1)) fun w => ∑ i ∈ s, f i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Γ.zero.build
  | @insert i s hi ih =>
    have hp := (h i (mem_insert_self _ _)).plus (ih (fun j hj => h j (mem_insert_of_mem hj)))
    simp only [card_insert_of_notMem hi, sum_insert hi]
    exact hp.weaken (by rw [Nat.succ_mul]; omega)

theorem Build.total [Fintype ι] {f : ι → X → F} (h : ∀ i, Build r Γ n (f i)) :
    Build r Γ (Fintype.card ι * (n+1)) fun w => ∑ i, f i w :=
  Build.sum univ (fun i _ => h i)

abbrev BuildMat (r : Rate) (Γ : View X F) (n : ℕ) (A : X → Matrix ι κ F) :=
  Plan r Γ n fun Δ => Δ.Mat A

variable {A B : X → Matrix ι κ F}

theorem View.Mat.build (h : Γ.Mat A) : BuildMat r Γ n A := Plan.pure h

theorem BuildMat.congr (h : BuildMat r Γ n A) (e : ∀ w, Γ.live w → A w = B w) :
    BuildMat r Γ n B :=
  h.post fun _ g hx i j => (hx i j).congr fun w hw => by rw [e w (g.1 w hw)]

theorem matrix [Fintype ι] [Fintype κ]
    (f : ∀ i j, Build r Γ n fun w => A w i j) :
    BuildMat r Γ (Fintype.card ι * Fintype.card κ * n) A := by
  rw [mul_assoc]
  refine Plan.uniform (P := fun i Δ => ∀ j, Δ.Has fun w => A w i j) ?_ ?_
  · exact fun _ _ _ h hx j => (hx j).mono h
  · exact fun i => Plan.uniform (P := fun j Δ => Δ.Has fun w => A w i j)
      (fun _ _ _ h hx => hx.mono h) (f i)

theorem school [Fintype ι] [Fintype κ] {μ : Type*} [Fintype μ]
    {A : X → Matrix ι μ F} {B : X → Matrix μ κ F} (ha : Γ.Mat A) (hb : Γ.Mat B) :
    BuildMat r Γ (Fintype.card ι * Fintype.card κ * (Fintype.card μ * 2))
      fun w => A w * B w := by
  apply matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact Build.total (n := 1) (f := fun k w => A w i k * B w k j) fun k =>
    (ha i k).times (hb k j)

end
end Delta
