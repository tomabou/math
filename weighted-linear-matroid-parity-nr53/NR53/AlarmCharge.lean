import NR53.AlarmStack

/-! Separate the fixed cost arithmetic for one stack frame from the semantics of the source and target arrays. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
variable {a : X} {B : ℝ} {l : Code F (Frame X) Result} {q : Code F (Frame X) Bool}
  {g : Code F (Frame X) (Frame X)} {j₀ : Code F (Frame X × Result) Result}
  {c₁ c₂ c₃ c₄ : ℕ}

def unitCharge (c₁ c₂ c₃ c₄ : ℕ) := c₁+c₂+c₃+c₄+7

def Runs {Y : Type} (p : Y × ℕ) (y : Y) (c : ℕ) (B : ℝ) :=
  p.1 = y ∧ (p.2:ℝ) ≤ c*B

structure Steps (u : Plan) (r : Addr → Bool) (a : X) (B : ℝ)
    (l : Code F (Frame X) Result) (q : Code F (Frame X) Bool)
    (g : Code F (Frame X) (Frame X)) (j₀ : Code F (Frame X × Result) Result)
    (c₁ c₂ c₃ c₄ : ℕ) : Prop where
  enough : 1 ≤ B
  base : ∀ z D, Runs (l.run (a,z,D)) (D,z,nil) c₁ B
  check : ∀ z D, Runs (q.run (a,z,D)) (test D (winning u z)) c₂ B
  act : ∀ z D, inside u (point u z) → Runs (g.run (a,z,D))
    (a,discard u z (point u z),limit u z D r) c₃ B
  done_ : ∀ z D f, Runs (j₀.run ((a,z,D),f))
    (report (winning u z).2.1 (point u z) f) c₄ B

theorem enough_one {u₁ u₂ : ℕ} (v : 1 ≤ B) (e : (u₁:ℝ) ≤ c₁*B) (r : (u₂:ℝ) ≤ c₂*B) :
    ((u₂+u₁+5:ℕ):ℝ) ≤ unitCharge c₁ c₂ c₃ c₄ * ((0:ℝ)+1)*B := by
  unfold unitCharge
  push_cast
  nlinarith [show (0:ℝ) ≤ c₃ by positivity,show (0:ℝ) ≤ c₄ by positivity]

theorem enough_more {u₁ u₂ u₃ u₄ t : ℕ} (v : 1 ≤ B) (e : (u₁:ℝ) ≤ c₁*B)
    (r : (u₂:ℝ) ≤ c₂*B) (s : (u₃:ℝ) ≤ c₃*B) (o : (u₄:ℝ) ≤ c₄*B)
    (a : (t:ℝ) ≤ unitCharge c₁ c₂ c₃ c₄ * ((k:ℝ)+1)*B) :
    ((u₂+u₁+u₃+u₄+7+t:ℕ):ℝ) ≤ unitCharge c₁ c₂ c₃ c₄ * (((k+1:ℕ):ℝ)+1)*B := by
  push_cast
  unfold unitCharge at *
  push_cast at *
  linarith

end NR53.Alarm
