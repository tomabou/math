import NR15.Crown.Head

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crown

open NR15.Ridge
open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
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

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}

theorem duration_step {B : Plate F n} (v : B.Points h L) (e₀ : i ∈ L)
    (w₀ : d ≤ (B.old i).2.1) :
    Ridge.duration (h i) (d+1) = Ridge.duration (B.old i) d := by
  cases d with
  | zero => exact (v.from_old i e₀).len.symm
  | succ d =>
    rw [Ridge.duration,Ridge.duration,cell_step (v.from_old _ e₀) w₀]

theorem tint (r₀ : Shelf s p h j L P₀) (v : ∀ i ∈ L, TrueDepth (h i))
    (e₀ : i ∈ L) (g : d < (h i).2.1) (y₀ : (Ridge.cell (h i) d).2.2.1 ≠ 0) :
    s (Ridge.head j (h i) i d) = s i := by
  induction r₀ generalizing d with
  | @flat p h j L P m _ b _ =>
    have u := (v i e₀).head.mp (b i e₀);omega
  | @high p h j L P B a m _ _ _ _ t r _ _ _ ih =>
    cases d with
    | zero => exact (r.price i e₀ (by rw [← t.coeff i e₀];exact y₀)).2
    | succ d =>
      have w := size_step t e₀
      have u := r.child i e₀
      have g₀ : d < (B.old i).2.1 := by omega
      rw [head_step (t.from_old i e₀) (t.head i e₀) g₀.le]
      rw [cell_step (t.from_old i e₀) g₀] at y₀
      exact ih _ u (fun l f => prior v t _ (r.subset _ u f)) rfl g₀ y₀

set_option maxHeartbeats 650000 in
theorem neighbours (r₀ : Shelf s p h i₀ L P₀) (v : ∀ i ∈ L, TrueDepth (h i))
    (e₀ : i ∈ L) (b₀ : j ∈ L) (g : d ≤ (h i).2.1) (g' : d ≤ (h j).2.1)
    (m : Ridge.head i₀ (h i) i d = Ridge.head i₀ (h j) j d) :
    Ridge.duration (h i) d = Ridge.duration (h j) d ∧ ∀ t ≤ d,
      Ridge.head i₀ (h i) i t = Ridge.head i₀ (h j) j t := by
  induction r₀ generalizing d with
  | @flat p h k L P m' _ b _ =>
    have u := (v i e₀).head.mp (b i e₀)
    rw [show d = 0 by omega]
    exact ⟨(b _ e₀).trans (b _ b₀).symm,fun t l => by rw [Nat.eq_zero_of_le_zero l];rfl⟩
  | @high p h k L P B a m' _ _ len _ t r l₀ _ _ ih =>
    cases d with
    | zero =>
      exact ⟨(len _ e₀).trans (len _ b₀).symm,fun t l => by rw [Nat.eq_zero_of_le_zero l];rfl⟩
    | succ d =>
      have gi : d ≤ (B.old i).2.1 := by have := size_step t e₀;omega
      have gj : d ≤ (B.old j).2.1 := by have := size_step t b₀;omega
      have prev (l) (u : l ∈ centers B.pin L) (k) (s : k ∈ B.cell l) :=
        prior v t k (r.subset _ u s)
      rw [head_step (t.from_old i e₀) (t.head i e₀) gi,
        head_step (t.from_old j b₀) (t.head j b₀) gj] at m
      have a₀ : B.pin j = B.pin i := by
        have x := (shelf (l₀ _ (r.child i e₀)) (i:=i) (prev _ (r.child i e₀)) rfl gi).1
        have y := (shelf (l₀ _ (r.child j b₀)) (i:=j) (prev _ (r.child j b₀)) rfl gj).1
        rw [m] at x
        exact Eq.trans (Eq.symm y) x
      rw [a₀] at m
      obtain ⟨v₀,q₀⟩ := ih _ (r.child i e₀) (prev _ (r.child i e₀)) rfl a₀ gi gj m
      rw [duration_step t e₀ gi,duration_step t b₀ gj]
      refine ⟨v₀,?_⟩
      rintro (_|l) hl
      · rfl
      rw [head_step (t.from_old i e₀) (t.head i e₀) (by omega : l ≤ _),
        head_step (t.from_old j b₀) (t.head j b₀) (by omega : l ≤ _),a₀]
      exact q₀ l (by omega)


end NR15.Crown
