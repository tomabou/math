import NR15.Frost.Layer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}

theorem Reopen.reuse (q : Reopen b h j L v v') (v₀ : Grid F) (a : agrees b L v v₀)
    (p : ∀ i ∈ L, Pile.top (h i) = Pile.top (h' i)) :
    Reopen b h' j L v₀ v' := by
  have d (i) (l : i ∈ L) : factor h' i = factor h i := by rw [factor,factor,p _ l]
  refine ⟨q.pivot,fun i l e u => q.dark i l e ((d i l) ▸ u),?_,?_⟩
  · intro i l e k t
    rw [q.next _ l e _ t,undo,undo,d _ l,d _ t,a _ l e _ t,a _ l e _ q.pivot]
    by_cases s : factor h i = 0
    · simp only [s,zero_mul]
    rw [a _ q.pivot (q.dark i l e s) _ t,a _ q.pivot (q.dark i l e s) _ q.pivot]
  · intro i l e k t
    have r := q.entry i l e k t
    simp only [link,p _ l,p _ t] at r ⊢
    exact r

theorem Ice.reuse (q : Ice b h j L ρ v)
    (p : ∀ i ∈ L, Equal (h i) (h' i)) (r : ∀ i ∈ L, ρ i = ρ' i)
    (a : agrees b L v v') : Ice b h' j L ρ' v' := by
  induction q generalizing h' ρ' v' with
  | leaf empty =>
    refine .leaf (fun i e => ?_)
    rw [← (p _ e).height,← r _ e]
    exact empty i e
  | @warm h j L ρ v upper kids ih =>
    have u (i) (l : i ∈ L) : link h i = link h' i := by
      rw [link,link,(p i l).top (Nat.zero_lt_of_lt (upper i l))]
    refine .warm (fun i l => ?_) (fun i l => ?_)
    · rw [← (p _ l).height,← r _ l]
      exact upper i l
    · have e : sub h L (link h i) = sub h' L (link h' i) := by
        ext k
        simp only [sub,Set.mem_setOf_eq,u _ l]
        exact and_congr_right fun t => by rw [u k t]
      rw [← e,← u i l]
      exact ih i l (fun k t => (p k t.1).pop) (fun k t => r k t.1)
        (fun k t x m y => a k t.1 x m y.1)
  | @cold h j L ρ v v₁ top e kids ih =>
    have z (i) (l : i ∈ L) := (p i l).top (top i l).1
    have u (i) (l : i ∈ L) : link h i = link h' i := by rw [link,link,z i l]
    refine .cold (fun i l => ?_) (e.reuse v' a z) (fun i l => ?_)
    · rw [← (p _ l).height,← r _ l]
      exact top i l
    · have eq : sub h L (link h i) = sub h' L (link h' i) := by
        ext k
        simp only [sub,Set.mem_setOf_eq,u _ l]
        exact and_congr_right fun t => by rw [u k t]
      rw [← eq,← u i l]
      exact ih i l (fun k t => (p k t.1).pop) (fun k t => congrArg (· - 1) (r k t.1))
        (fun _ _ _ _ _ => rfl)


end NR15.Frost
