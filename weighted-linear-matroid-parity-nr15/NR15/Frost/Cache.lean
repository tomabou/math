import NR15.Frost.Price
import NR15.Frost.Climb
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
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}

variable {w₀ : Cache F}
set_option quotPrecheck false
local notation "x₀" => ((m₀,d₀,v) : RowBook F)
local notation "x₁" => ((m₁,d₀,v) : RowBook F)

theorem Alike.jump (a : Alike d₀ m₀ m₁) (i : ℕ) :
    frozen x₀ i = frozen x₁ i := by
  simp only [frozen,a.flag,(a.dark i).depth]

theorem Alike.test (a : Alike d₀ m₀ m₁) (i : ℕ) :
    opening x₀ i = opening x₁ i := by
  have h : rank x₀ = rank x₁ := by simp only [rank,a.entry]
  rw [opening,opening,h]
  dsimp only
  rw [a.flag]

theorem Alike.update (a : Alike d₀ m₀ m₁) :
    renew x₀ = renew x₁ := by
  have e : size x₀ = size x₁ := by simp only [size,a.entry]
  have l (i) : cut x₀ i = cut x₁ i := by simp only [cut,a.flag,(a.dark i).depth]
  have f (i) : line x₀ i = line x₁ i := by
    have p : pos x₀ i = pos x₁ i := by simp only [pos,a.entry]
    have u (j) : scalar x₀ j = scalar x₁ j := (a.dark j).value
    have h (k) : unroll x₀ i k = unroll x₁ i k := by simp only [unroll,u,p]
    rw [line,line,select,select,a.test,a.jump,e,funext h]
  rw [renew,renew,newer,newer,funext l,funext f,e]

theorem Alike.due (a : Alike d₀ m₀ m₁) :
    cost x₀ = cost x₁ := by
  have e : size x₀ = size x₁ := by simp only [size,a.entry]
  have q (i) : priceAt x₀ i = priceAt x₁ i := by rw [priceAt,priceAt,a.test,e]
  unfold cost
  rw [funext q,e]

theorem Alike.popped (a : Alike d₀ m₀ m₁) :
    ∀ i, Shade ((renew x₀).1 i) ((restoreAll m₀).2 i) ((restoreAll m₁).2 i) := by
  intro i
  change Shade (tab 0 (size x₀) (cut x₀) i)
    (tab _ (size x₀) (popAt m₀.2) i) (tab _ (size x₁) (popAt m₁.2) i)
  have e : size x₁ = size x₀ := by simp only [size,a.entry]
  rw [e]
  by_cases t : i < size x₀
  · rw [tab_in _ _ t,tab_in _ _ t,tab_in _ _ t]
    unfold cut
    dsimp only
    rw [popAt,popAt,← a.flag]
    split
    · exact (a.dark i).pop
    exact a.dark i
  rw [tab_out _ _ (le_of_not_gt t),tab_out _ _ (le_of_not_gt t),tab_out _ _ (le_of_not_gt t)]
  exact ⟨rfl,fun _ _ _ => rfl⟩


end NR15.Frost
