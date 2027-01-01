import FastLDMI.Arms.TJ.Queue.Name

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

variable {W : List (Label (Idx A I) K)} {Y : Label (Idx A I) K}
    {U : Finset (Idx A I)} {φ : Idx A I → Idx A I} {n : ℕ}
    {ρ : I → K} {o : Order (Idx A I)} {omitAt : ℕ → Bool}

variable {F : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

open Shield

variable {Q : I → ℤ} {price : V → ℤ}

theorem Program.coherent (p : Program h B s l C v z L J T π H)
    (e : ∀ j ∈ l, Coherent (J j) Q) :
    Coherent (feed π J H) (Lane.split 0 Q) := by
  obtain ⟨a⟩ := p.nonempty
  have m := p.source.listed a
  constructor
  · intro x y b w
    induction x using Lane.cases with
    | v i => exact (b rfl).elim
    | u i =>
      induction y using Lane.cases with
      | u j => rfl
      | v j => exact (w rfl).elim
  intro x y k b w
  induction x using Lane.cases with
  | u i => exact (b rfl).elim
  | v i =>
    induction y using Lane.cases with
    | u j => exact (w rfl).elim
    | v j =>
      induction k using Lane.cases with
      | u k => exact (e _ (p.source.listed k)).head i j b w
      | v k =>
        change H i k ≠ 0 at b
        change H j k ≠ 0 at w
        rw [← p.fit _ m] at b w
        exact (e _ m).row i j k b w

theorem above_grade (e : ∀ i, Fiber s price (Q i) (v i)) (x : Idx A I) :
    Fiber s price (Lane.split 0 Q x) (above A v x) := by
  induction x using Lane.cases with
  | u i => exact fun _ _ m => (m rfl).elim
  | v j => exact e j

theorem Table.mono [DecidableEq K] (p : Queue.Table h B s l C v z L J T π H W F)
    (g : ∀ i, Fiber s price (Q i) (v i))
    (e : ∀ j ∈ l, Coherent (J j) Q) :
    ∀ i, Mono s price (F.arm i) :=
  p.report.uniform.mono (p.plan.coherent e) p.sheet (above_grade g)

theorem above_image (q : Image D v a) : Image D (above A v) (push A a) := by
  constructor
  · intro r y x e
    rw [above_row]
    induction x using Lane.cases with
    | u i => rfl
    | v j => exact q.restrict r y j (fun k => e (pos_push.mpr k))
  intro ρ w
  obtain ⟨r,k,h⟩ := q.extend (fun i => ρ (Lane.pos i))
    (fun i n => w _ (fun m => n (pos_push.mp m)))
  refine ⟨r,k,?_⟩
  rw [above_row,h]
  funext x
  induction x using Lane.cases with
  | u i => exact (w _ src_push).symm
  | v j => rfl

end Queue

end
end FastLDMI.Arms.TJ
