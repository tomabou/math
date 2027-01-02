import NR15.Peak.Frame

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Peak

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
open NR15.Crown NR15.Handoff
variable {goal : Target F X n} {a₀ a₁ a₂ : Bank.Old F n} {b₀ b₁ b₂ : Bank.New F n}
  {P₁ : Bank.Page} {m₁ m₂ : Mem ℕ} {G₁ G₂ : Matrix (Fin n) (Fin n) F}
local notation "cost" => fun (y : Cabinet F) => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst y))))
variable {m₀ : Mem ℕ} {src : Meter.Source F n} {book : Mem Bank.Page} {S E : Set (Fin n)}

theorem separate (a : Aligned c) (g : c.pin j ≠ c.pin i) :
    Reach.share j c i = 0 := by
  rw [← Leaflet.time_eq a]
  apply Finset.sum_eq_zero
  intro l _
  simp [Balance.flag,Tower.bay,g]

theorem credit_eq (src : Meter.Source F n) (q : a₀.owner i = a₀.owner j) :
    credit src a₀ i = credit src a₀ j := by
  simp only [credit,Slope.cell,Slope.bundle,q]

theorem distance [NeZero n] (h : Fit src goal C a₀ b₀)
    (g : src.root j ≠ src.root i) :
    |(Reach.share j (Meter.system a₀) i : ℤ) - Reach.share j (deck n b₀.state) i| ≤
      credit src a₀ j := by
  obtain ⟨M,N,q⟩ := h.matchable
  unfold Match at q
  have u : 0 ≤ credit src a₀ j := by unfold credit;positivity
  by_cases e : a₀.owner j = a₀.owner i
  · refine q.distance u (j:=a₀.owner i) rfl ?_ g.symm
    intro x y k m
    rw [← credit_eq src ((show a₀.owner x = _ from y).trans e.symm)]
    exact h.back _ _ m
  have k : currentPin n b₀.state j ≠ currentPin n b₀.state i :=
    fun t => e (q.groups _ _ t)
  rw [separate (c:=Meter.system a₀) (Leaflet.aligned q.old) e,
    separate (c:=deck n b₀.state) (Leaflet.aligned q.new) k]
  simpa using u

theorem Fit.distance [NeZero n] (h : Fit src goal C a₀ b₀) : Reach.Distance src 8 a₀ b₀ := by
  constructor <;> intro m _ j e <;>
    have u := abs_le.mp (Peak.distance h e) <;> unfold credit at u <;> omega


end NR15.Peak
