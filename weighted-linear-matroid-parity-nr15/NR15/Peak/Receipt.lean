import NR15.Peak.Top
import NR15.Peak.Vertex
import NR15.Peak.Default
import NR15.Peak.Path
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

variable [NeZero n] [Fintype X]

theorem build (d : Common src goal C) (y : Start src goal a₁)
    (w : Bank.Release r a₁ a₀ P₁ o) (s : r.side = goal.color)
    (f : Bank.Receipt goal r a₁ a₀ b₀ b₁ P₁ G m₀ L₁ k)
    (active : ∀ j ∈ Bank.area r, r.hours j = P₁.2.1) (q : Fit src goal C a₀ b₀) :
    Fit src goal C a₁ b₁ := by
  obtain ⟨K,M,N,z,v,v',l₀,m,rfl,_,_⟩ := f
  obtain ⟨W,a⟩ := y.roots
  have u := top d w s m a q
  refine ⟨⟨W,N,u⟩,?_⟩
  intro j i e
  by_cases b : j = r.top j ∨ r.hours j = 0
  · exact default_price w m active q.back b e
  exact vertex d y w u m.settled.level.tolls b e

theorem process (h : Common src goal C)
    (v : Chain.Process goal book d k R a₁ a₀ S E t b₀ b₁ m₀ L₁ G l)
    (a : Start src goal a₁) (g : j ∈ E)
    (b : Repair.length (a₁.pile j) = Repair.length (a₀.pile j) + t)
    (w : Fit src goal C a₀ b₀) : Fit src goal C a₁ b₁ := by
  induction v with
  | single e _ s _ f => exact build h a e s f (precise e g b) w
  | pair _ _ sub v u i₀ i₁ =>
    have l := bound_duration v.path j
    have z := bound_duration u.path j
    exact i₁ a (sub (v.path.support g)) (by omega) (i₀ (a.next u.path) g (by omega) w)


end NR15.Peak
