import FastLDMI.Global.Marked.One

/-! # The deterministic cap-doubling loop on marked raw states -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

open Doubling

variable [DecidableEq K] {c₀ : Controller (Fin n) I K} {x₀ x₁ x₂ : Packet (Fin n) I K}
  {data₀ : Data (Fin n) I} {τ₁ : ℕ} {C : Cargo (Fin n) I K} {k j l p z : ℕ}
  {A₀ : Mat (Axes (Fin n) I) K} {B₀ : Numeric.Tree (Fin n) W}
  {D₀ : Distance.MatrixD (Axes (Fin n) I) W}
  {y₀ : Numeric.Face (Fin n) I K}
  {X₀ : Store (Axes (Fin n) I) K} {L₀ : Square (Fin n) I K}

/-- The header, success test and cap updates are the metered arithmetic
programs from the numerical doubling loop. -/
inductive Loop (c : Controller (Fin n) I K) (α : I → ℤ) (data : Data (Fin n) I) :
    Packet (Fin n) I K → Cap → Packet (Fin n) I K → ℕ → Prop
  | stop {x q y k} (go : attempt c α (x,(header data q).out) (y,0) k) :
      Loop c α data x q y (Doubling.overhead data q 0 + k)
  | more {x q v g k y l} (go : attempt c α (x,(header data q).out) (v,g) k)
      (p : 0 < g) (tail : Loop c α data v (Chart.afterCap q g) y l) :
      Loop c α data x q y (Doubling.overhead data q g + k + Doubling.advance q g + l)

def batchOp (c : Controller (Fin n) I K) (α : I → ℤ) (data : Data (Fin n) I) :
    Task (Packet (Fin n) I K) (Packet (Fin n) I K) :=
  fun x y a => ∃ k, Loop c α data x start y k ∧ a = 4+k+1

theorem unique (s : c₀.side.locate.Deterministic)
    (h : Loop c₀ α data₀ x₀ q x₁ k) (r : Loop c₀ α data₀ x₀ q x₂ j) :
    x₁ = x₂ ∧ k = j := by
  have det : Task.Deterministic (attempt c₀ α) := attempt_det s α
  induction h generalizing x₂ j with
  | stop go =>
    cases r with
    | stop u =>
      obtain ⟨eq,rfl⟩ := det go u
      exact ⟨(Prod.mk.inj eq).1,rfl⟩
    | more u p =>
      have eq := (Prod.mk.inj (det go u).1).2
      omega
  | more go p _ ih =>
    cases r with
    | stop u =>
      have eq := (Prod.mk.inj (det go u).1).2
      omega
    | more u _ w =>
      obtain ⟨eq,rfl⟩ := det go u
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨rfl,rfl⟩ := ih w
      exact ⟨rfl,rfl⟩

theorem batch_det (s : c₀.side.locate.Deterministic) (α : I → ℤ) :
    Task.Deterministic (batchOp c₀ α data₀) := by
  rintro x y z i j ⟨a,v,rfl⟩ ⟨b,w,rfl⟩
  obtain ⟨rfl,rfl⟩ := unique s v w
  exact ⟨rfl,rfl⟩

end
end FastLDMI.Global.Marked
