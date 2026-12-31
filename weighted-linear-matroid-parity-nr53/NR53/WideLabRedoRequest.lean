import NR53.WideLabGather
import NR53.CableSignal
import NR53.CableView
import NR53.ReachPaid

/-! D.5. The observed price and grade are exact because the boundary has zero total cost and grade. The test vector only has to specify the projective line. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {X Y : List I} {E T R U : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {h : v a = 1}
  {δ : I → F}

variable {α β : Structure I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}

open Replace.Adaptive
open scoped Classical
variable [DecidableEq F] {τ : Session F I} {o o' : ℕ} {Δ : Set I} {grades : ℕ → ℤ}

structure Redo (τ : Session F I) (grades : ℕ → ℤ) (Δ : Set I)
    (o : ℕ) (L : Set I) (w d l : ℤ) (b : I) (B : Op) : Prop where
  valid : o < τ.arg.1.1
  zone : ∀ i, τ.group o i ↔ i ∈ L
  time : τ.duration o = l
  price : τ.target o = w
  grade : grades o = d
  trial : ∀ (Z Y : List I) (k : I), Z.Nodup → Exactly Δ L Z →
    Boundary b Y k → k ∈ L → vac (pivot B Z Y 1) ≠ 0 → Remote (pivot B Z Y) L →
    Proportional (τ.input o) (outCol (pivot B Z Y) k)

def Marks (τ : Session F I) (grades : ℕ → ℤ) (o o' : ℕ)
    (L : Set I) (t : I → ℤ) :=
  ∀ r, o ≤ r → r < o' → ∃ i, i ∈ L ∧ t i = grades r ∧ Signal τ r i

structure UpdatedTape (τ : Session F I) (grades : ℕ → ℤ) (o : ℕ) (C₀ : Op)
    (α : Structure I) (π p s : I → ℤ) (P : FamilyOut F I) (A₁ : Op) : Prop where
  tape : Taped (WrittenAt τ) true o α π p s P A₁
  balance : τ.Balanced o (o+α.nodes) α.zone p
  shows : τ.Shows (o+α.nodes) (C₀.trans A₁)
  marks : Marks τ grades o (o+α.nodes) α.zone s

theorem UpdatedTape.high (m : UpdatedTape τ grades o C₀ α π q t P A₁)
    (pos : 0 < l) (held : a ∈ α.zone) (allow : Allowed q t a v)
    (legal : Legal q t A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (small : ∀ i ∉ α.zone, v i = 0) (width : ∀ i, v i ≠ 0 → q i - q a < 2*l)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch q a m) t
      (installed P q A a v) (stars F a α.zone))
    (z : WrittenAt τ (o+α.nodes) α.zone π q t l a v (A₁.trans (liftAt A a v h)))
    (sh : τ.Shows (o+α.nodes+1) (C₀.trans (A₁.trans (liftAt A a v h))))
    (b : t a = grades (o+α.nodes)) (sg : Signal τ (o+α.nodes) a) :
    UpdatedTape τ grades o C₀ (.stretchBy l α) π (stretch q a l) t
      (installed P q A a v) (A₁.trans (liftAt A a v h)) := by
  refine ⟨.raise m.tape pos held allow legal off small (fun _ => width) all z,?_,?_,?_⟩
  · rw [Structure.nodes,← Nat.add_assoc];exact m.balance.rise z
  · rw [Structure.nodes,← Nat.add_assoc];exact sh
  intro i hi he
  rw [Structure.nodes,← Nat.add_assoc] at he
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with r|rfl
  · exact m.marks _ hi r
  · exact ⟨a,held,b,sg⟩

end NR53.Wedge.Spin.Deferred
