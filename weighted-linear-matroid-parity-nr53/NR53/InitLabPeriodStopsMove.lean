import NR53.InitLabPeriodStops

/-! Prices of marked axes do not change through a strong numerical movement. The archived prices and labels therefore survive. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Phys.Reader Wedge.Recover
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m H d t N : ℕ}
  {i j a k : Fin n} {L K : Set (Fin n)} {s p π r : Fin n → ℤ}
  {u g z z' : Fin n → Pile F} {B : Plate F n} {P : FamilyOut F (Fin n)}
  {γ : Fin n → Bool} {root : Fin n → Fin n} {c : Stock F} {t₁ : Palette n m}
  {A : Tagged F (Fin n) (Fin m)} {α : Fin n → Fin m → Prop}
  {μ ρ : Fin n → ℕ} {σ τ : Fin n → Set (Fin n) → Prop}
  {x y : Cabinet F}
variable [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ G}
  {S : Set G} {pieces : G → FamilyOut F (Fin n)}

theorem Fenced.map (e : Fenced μ σ u L j)
    (f : ∀ k M, M ⊆ L → k ∈ M → σ k M → τ k M)
    (q : Bands.Tree γ u L j) : Fenced μ τ u L j := by
  induction e with
  | stop b t => exact .stop b (f _ _ Set.Subset.rfl q.here t)
  | more b h ih =>
    refine .more b ?_
    intro i v
    exact ih i v (fun k M s => f k M (fun {_} l => (s l).1))
      (q.down v (fun i t => Nat.zero_le _ |>.trans_lt (b i t)))

theorem Sheltered.map (e : Sheltered μ σ x) (b : Bands.Ordered n x)
    (f : ∀ k M, k ∈ M → σ k M → τ k M) : Sheltered μ τ x :=
  fun i => (e i).map (fun k M _ => f k M) (b i)

theorem Stops.copy (e : Stops c α γ s π H z j L)
    (copy : Retained c z z' L) (fees : ∀ i ∈ L, 0 < c.mark i.val → r i = π i) :
    Stops c α γ s r H z' j L := by
  cases e with
  | pair b m => exact .pair b m
  | kept w m l y =>
    obtain ⟨p,u,A,x⟩ := y
    exact .kept w m l ⟨p,u,A,x.pos,x.level,x.cells.trans copy,
      fun i a => fees i a (x.pos _ a) ▸ x.history i a,x.tags,x.slot⟩
  | hidden w m l y =>
    exact .hidden w m l (fun i h =>
      (copy i h 0 (Nat.zero_lt_one.trans_eq (l i h).symm)).symm.trans (y i h))

theorem Locked.price (e : Locked d t μ ρ x) (pos : 0 < d)
    (w : Front.Walk R x pieces y) (u : t + leftTime x < d+2)
    (i : Fin n) (b : 0 < μ i) : leafPrice n y i = leafPrice n x i := by
  induction w generalizing t with
  | stop => rfl
  | @step U G _ D R x y P w _ ih =>
    have f := w.le
    have q := (e.next pos w (by omega)).1
    have h : (piles n x i).1 ≠ 0 :=
      fun z => ((b.trans_le (e.time i).held).ne' ((e.depth i).head.mp z))
    rw [ih q (by rw [Look.spent];omega),StepView.quote w i,
      Recording.shift,ite_eq_right (fun z => h z.1),add_zero]

end NR53.Branched.Rescan.Period
