import NR15.Sameness.Vertex
import NR15.Span.Bound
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

structure Common (src : Meter.Source F n) (goal : Target F X n)
    (C : Matrix (Fin n) (Fin n) F) : Prop where
  root : src.root = Recording.label goal.task
  color : src.color = goal.color
  bits : goal.color = Branched.rowBits n goal.rows
  toll : Tolls goal.task goal.init
  near : ∀ i, goal.init i ≤ leafPrice n src.start i + 8
  hits : ∀ i, leafPrice n src.start i ≠ goal.init i → i ∈ src.hit
  unit : IsUnit C
  inside : Internal src.root C

def credit (src : Meter.Source F n) (a : Bank.Old F n) (j : Fin n) : ℤ :=
  8 * (Reach.count src (Slope.cell a j) : ℤ)

def Back (src : Meter.Source F n) (a : Bank.Old F n) (b : Bank.New F n) :=
  ∀ j i, b.change⁻¹ j i ≠ 0 → evalAt n b.state.1.1.1.2 i ≤ a.price j + credit src a j

def Match (src : Meter.Source F n) (goal : Target F X n) (C : Matrix (Fin n) (Fin n) F)
    (a : Bank.Old F n) (b : Bank.New F n) (M N : (Fin n → F) →ₗ[F] (Fin n → F)) :=
  Sameness.Join src.root goal.color (Meter.system a) (deck n b.state) a.price
    (evalAt n b.state.1.1.1.2) a.matrix b.change C M N

structure Fit (src : Meter.Source F n) (goal : Target F X n) (C : Matrix (Fin n) (Fin n) F)
    (a : Bank.Old F n) (b : Bank.New F n) : Prop where
  matchable : ∃ M N, Match src goal C a b M N
  back : Back src a b

theorem join [NeZero n] [Fintype X] (c : Common src goal C)
    (a : Roots src.root a₁.owner goal.color a₁.price a₁.pile a₁.matrix M)
    (p : Corrected goal a₁.owner a₁.price a₁.pile a₁.matrix b₁.change (b₁.state,v))
    (l : Levelled goal.task a₁.owner b₁.state v (Bank.surface a₁ b₁) N)
    (e : Pulls b₁.change N (Gauge.relabel M C)) :
    Match src goal C a₁ b₁ M N := by
  have y := Leaflet.roots_from_level l
  rw [p.side,← c.root] at y
  refine ⟨a,y,by rw [c.root];exact Phys.Reader.binary _,e,c.unit,c.inside,?_,l.safe,p.prices,
    p.localD,p.invert⟩
  obtain ⟨_,_,_,_,_,A,_,h,w⟩ := l.listed
  intro i j f
  change currentPin n b₁.state i = currentPin n b₁.state j at f
  rw [h] at f
  exact w i j ((home_iff _ _ _).mp f)


end NR15.Peak
