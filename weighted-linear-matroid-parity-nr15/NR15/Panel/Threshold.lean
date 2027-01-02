import NR15.Panel.Series

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict} {s₀ : Mem Bool}
namespace Panel
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}


/-- Threshold and physical tile size. -/
abbrev Limits := ℕ × ℕ
abbrev Stop (F : Type) := (Limits × Material) × Page F

def spill (z : Stop F) := decide (z.1.1.1 < len z.2)
def hand (z : Stop F) : Material × WP.Batch.Driver (Page F) :=
  let B := z.1.1.2
  (z.1.2,(B,B,B,len z.2),z.2)
def drained (z : Stop F) := if spill z then refresh (blockKernel F) (hand z) else z.2

def finalize (k : ℕ) (δ : ℝ) : Row (Stop F) (Page F) :=
  fun z y T => 1 ≤ T ∧ y = drained z ∧
    (spill z = true → perform (blockKernel F) k δ (hand z) y T)

theorem bill_finalize (k : ℕ) (s : 0 < δ) :
    Bill F (finalize (F:=F) k δ) := by
  have x : Bill F (fun z : Stop F => perform (blockKernel F) k δ (hand z)) := by
    apply Bill.uniform
    intro I a y T r
    have b : Budget T := fun i => le_trans (le_add_of_nonneg_left (by positivity)) (r i).1
    exact ((show Fixed F (hand (F:=F)) by circuit).paid a b).seq
      ((bill_perform _ _ s).paid r)
  have y : Bill F (fun (z : Stop F) v T => z.2 = v ∧ 1 ≤ T) :=
    Bill.fit _ (by circuit) (fun z => z)
  exact Bill.by_flag spill (by circuit) x y fun {z v T} r =>
    ⟨r.1,r.2.2,fun h => ⟨by rw [r.2.1,drained,ite_eq_right h],r.1⟩⟩

def cool (s m : ℕ) (b : Board) (w : Mem ℕ) (lo hi : ℕ) (a : Page F) : Stop F :=
  (((s,m),material b w lo hi),a)

def RunFits (k : ℕ) (δ : ℝ) (M B m p : ℕ) (τ : ℝ) :=
  FlatPrice (m,m,m,p) δ k M B τ

theorem passes {M B p : ℕ} (y : Within M B b w lo hi)
    (e : (extent b:ℝ)+1 ≤ τ)
    (r : p < len a₁ → RunFits k δ M B m (len a₁) τ) :
    finalize k δ (cool p m b w lo hi a₁) (drained (cool p m b w lo hi a₁)) τ := by
  refine ⟨le_trans (le_add_of_nonneg_left (by positivity)) e,rfl,?_⟩
  intro u₁
  rw [drained,ite_eq_left u₁]
  exact perform_ok (dr:=((m,m,m,len a₁),a₁)) (blockKernel F) y (r (of_decide_eq_true u₁)) e

def Good (p : ℕ) (a : Page F) := (∀ j, skip a j ≤ len a) ∧ len a ≤ p
theorem cooled (p m : ℕ) (z : Firm b D) (h : upper b D w)
    (r : Honest b D lo hi (cell a₁)) (x : ∀ j, skip a₁ j ≤ len a₁) :
    let a := drained (cool p m b w lo hi a₁)
    Good p a ∧ Honest b D lo hi (cell a) ∧
      len a = if p < len a₁ then 0 else len a₁ := by
  dsimp only
  by_cases l : p < len a₁
  · rw [drained,ite_eq_left (show spill (cool p m b w lo hi a₁) = true from decide_eq_true l),ite_eq_left l]
    have g : Honest b D lo hi ((blockKernel F).raw ((m,m,m,len a₁),a₁)) := by
      intro j a i u v l; rw [raw];exact r _ a _ u v l
    exact ⟨⟨fun _ => le_rfl,Nat.zero_le _⟩,flush z h g,rfl⟩
  rw [drained,ite_eq_right (show spill (cool p m b w lo hi a₁) ≠ true from mt of_decide_eq_true l),ite_eq_right l]
  exact ⟨⟨x,le_of_not_gt l⟩,r,rfl⟩

end Panel
end NR15.Gate
