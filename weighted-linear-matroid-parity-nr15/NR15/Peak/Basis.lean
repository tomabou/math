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
variable {W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {U₀ U₁ : (Fin n → F) →ₗ[F] (Fin n → F)}

structure Start (src : Meter.Source F n) (goal : Target F X n) (a : Bank.Old F n) : Prop where
  roots : ∃ W, Roots src.root a.owner goal.color a.price a.pile a.matrix W
  price : Sameness.leaf (Meter.system a) a.price = leafPrice n src.start

theorem descend (w : Bank.Release r a₁ a₀ P₁ o) (s : r.side = goal.color)
    (h : Roots src.root a₁.owner goal.color a₁.price a₁.pile a₁.matrix W) :
    Roots src.root a₀.owner goal.color a₀.price a₀.pile a₀.matrix (r.inverseOn W) := by
  rw [w.first,w.money,← s] at h
  rw [w.next,w.cost,w.grid,← s]
  exact (w.divided.refine h).1

theorem Start.pass (q : Start src goal a₁) (w : Bank.Release r a₁ a₀ P₁ o)
    (s : r.side = goal.color) : Start src goal a₀ := by
  obtain ⟨_,u⟩ := q.roots
  refine ⟨⟨_,descend w s u⟩,?_⟩
  have l : startPrices a₁.pile a₁.owner a₁.price = leafPrice n src.start := q.price
  rw [w.first,w.money] at l
  change startPrices a₀.pile a₀.owner a₀.price = _
  rw [w.next,w.cost,w.divided.origin,l]

theorem outcome_roots [NeZero n] (d : Common src goal C)
    (m : Bank.Outcome goal r a₁ a₀ b₀ P₁ K M N G z v v' l₀ L₁) :
    Roots src.root (currentPin n b₀.state) goal.color (cost b₀.state)
      (piles n b₀.state) K M := by
  have q : Levelled goal.task r.top (Bank.pinState r b₀) v K M :=
    ⟨m.eligible.matrix,m.eligible.typed,m.eligible.listed,m.eligible.safe,m.eligible.tolls⟩
  have y := Leaflet.roots_from_level q
  rw [← d.root,m.before.side] at y
  exact y

theorem pulls [NeZero n] (d : Common src goal C) (w : Bank.Release r a₁ a₀ P₁ o)
    (s : r.side = goal.color)
    (m : Bank.Outcome goal r a₁ a₀ b₀ P₁ K M N G z v v' l₀ L₁)
    (a : Roots src.root a₁.owner goal.color a₁.price a₁.pile a₁.matrix W)
    (q : Fit src goal C a₀ b₀) :
    Pulls (G * b₀.change * r.change) N (Gauge.relabel W C) := by
  obtain ⟨A,B,h⟩ := q.matchable
  unfold Match at h
  have e : A = r.inverseOn W := Leaflet.unique h.old (descend w s a) h.binary
  have f : B = M := Leaflet.unique h.new (outcome_roots d m) h.binary
  subst A B
  exact (m.settled.link.comp h.link).comp (fun x => r.inverseOn_pulls W (Matrix.toLin' Cᵀ x))


end NR15.Peak
