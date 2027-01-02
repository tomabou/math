import NR15.Crown.Gauged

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
variable {d : Fin n → ℤ} {J : Matrix (Fin n) (Fin n) F}

def Shown (q : Fin n → Y) (z : Cabinet F) (K : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, q i = q j → currentPin n z i ≠ currentPin n z j →
    Front.edge (Repair.printed z) i.val j.val = K i j

theorem exposed_edges (j : Walk A z P z') (c : Partitioned q A)
    (k : Rect z v K) (l : leftTime z ≤ T) (m : AgreesOn q C K)
    (a : Uncut J root (piles n z) (Wedge.home A) B.B C M) :
    ∀ L₀, Rect z' (action^[T] (z,v)).2 L₀ →
      Shown q z' L₀ := by
  induction j generalizing C K M T v with
  | stop y i =>
    rw [idle (_,v) i]
    intro r h i j e b
    rw [rect_unique h k,← m i j e]
    rw [(Phys.printed y.root.data).1] at b
    exact (y.root.data.mat _ _).trans (a.exterior b).symm
  | @step U H _ B A z y P w _ ih =>
    have t := w.le
    have p := w.pos
    cases T with
    | zero => omega
    | succ T =>
      obtain ⟨_,a',_⟩ := event w a
      rw [Function.iterate_succ_apply,one w]
      exact ih (c.step w) (step_rect w k) (by rw [Look.spent];omega)
        (m.transport (c.tick w)) a'

/-! Return the canonical heads and a feasibility certificate for the next level, alongside the pricing and table guarantees of the original sweep. -/
theorem prepared_edges (w : Prepared q d z v A P K M root) :
    ∀ L₀, Rect (sweep (z,v)).1 (sweep (z,v)).2 L₀ →
      Shown q (sweep (z,v)).1 L₀ := by
  have j := Front.walk w.ready
  rw [show (sweep (z,v)).1 = conclude z from sweep_fst j le_rfl v]
  exact exposed_edges j w.partition w.matrix le_rfl (fun _ _ t => onChildren_same t) w.uncut



end NR15.Crown
