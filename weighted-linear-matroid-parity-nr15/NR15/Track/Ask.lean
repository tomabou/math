import NR15.Track.State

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
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (Gate.rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict} {s₀ : Mem Bool}
open Panel
open Rebase
namespace Track
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}
variable {pages pages' : Mem (Page F)}
variable {b₁ : Board} {D₀ : Factors F} {j₀ : ℕ}
variable {a₀₀ : Meter} {rep : Horizon.Report F} {ζ ρ μ ν : ℕ}
variable {d₁ : Split} {w₀₀ : Mem ℕ}
variable {h₁ : Horizon.Frame u b c D D' t a₀₀}
variable {z₀ : ℕ × ℕ × ℕ} {d₂ : Split} {ξ χ₀ : ℝ}
variable {p₁ : Style} {s₁ s₂ : Shelf F}
variable {c₀ : Board} {D₁ : Factors F}
variable {rep₁ : Horizon.Report F} {z : Alight.Result}
variable {kit : Kit} {level : Level} {cache cache' : Cache F}
  {pos : 0 < δ}

abbrev Request (F : Type) := ((Kit × Board) × Cache F) × (Board × Factors F) × Tape × Meter
def request (l : Kit) (b : Board) (s : Cache F) (c : Board) (D : Factors F)
    (t : Tape) (a : Meter) : Request F := (((l,b),s),(c,D),t,a)
def setup (x : Request F) : Panel.Record F :=
  ((cap (mode x.1.1.1),x.1.1.2),cuts x.1.2.2,x.1.2.2.2)
def station (x : Request F) :=
  let b := x.1.1.2
  let y := x.2
  (Horizon.desk (plan x.1.1.1) b y.1.1 y.1.2 y.2.1 y.2.2 (cuts x.1.2.2)
    (inspect (setup x)),x.1.2.1)

def ask (k : ℕ) (pos : 0 < δ) : Row (Request F) (Horizon.Report F) :=
  fun x rep T => (reads (setup x):ℝ)+1 ≤ T ∧ ∃ t,
    Horizon.replay (sensor F) k pos (station x) rep t ∧ t ≤ T

theorem bill_ask (k : ℕ) (pos : 0 < δ) : Bill F (ask (F:=F) k pos) := by
  apply Bill.uniform
  intro I x y T r
  choose t q z using fun i => (r i).2
  have v : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (r i).1
  have a := ((show Fixed F (@setup F) by circuit).paid x v).seq
    ((Paid.pull quick_inspect (fun i => setup (x i))).mono (fun i => (r i).1))
  let f := fun x : Request F × Glass F =>
    let b := x.1.1.1.2
    let y := x.1.2
    (Horizon.desk (plan x.1.1.1.1) b y.1.1 y.1.2 y.2.1 y.2.2 (cuts x.1.1.2.2)
      x.2,x.1.1.2.1)
  exact ((Paid.input.pair a).thenFixed (show Fixed F f by unfold f;circuit) v).seq
    (((Horizon.paid_replay (sensor F) k pos).paid q).mono z)

def overhead (u : Spec) := tall u * (Census.segments u+2)+1
def search (u : Spec) (D : Factors F) (P : Finset ℕ) (τ : ℝ) (n : ℕ) :=
  Horizon.spent u D P τ n (Horizon.rounds u) + 1 + overhead u

def escrow (l : Kit) (a : Level) (s : Cache F) (m : ℕ) :=
  Horizon.pledge (plan l) a.τ m + reserve l a s

theorem Running.query (v : Running kit level b D cache) (e : Context kit level)
    (z : Horizon.Frame (plan kit) b c D D' t a₀₀)
    (f : Rates (plan kit) D' δ k level.τ) (pos : 0 < δ) :
    ∃ P i m y T, Horizon.Useful (plan kit) b c D D' t a₀₀ P i y m ∧
      ask k pos (request kit b cache c D' t a₀₀) y T ∧
      T + escrow kit level cache m ≤ potential kit level b D cache +
        search (plan kit) D' P level.τ (Horizon.aim (plan kit) a₀₀ t i) := by
  obtain ⟨P,i,m,y,T,g,r,p₀⟩ := (v.prepared e z f).apply pos v.tag
  have t₁ : 0 ≤ T := zero_le_one.trans r.1
  let u := plan kit
  have h₁ : reads (setup (request kit b cache c D' t a₀₀)) + 1 ≤ overhead u := by
    change extent b * ((cuts cache.2).1+1+1) + 1 ≤ _
    rw [v.store.amount]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ v.fit.bound) _
  refine ⟨P,i,m,y,T+overhead u,g,⟨(le_trans (by exact_mod_cast h₁ :
    (reads (setup (request kit b cache c D' t a₀₀)):ℝ)+1 ≤ overhead u)
    (le_add_of_nonneg_left t₁)),T,r,le_add_of_nonneg_right (by positivity)⟩,?_⟩
  unfold escrow potential search
  dsimp only [u]
  linarith only [p₀]

theorem Context.escrow_nonneg (e : Context kit level) (s : Cache F) (m : ℕ) :
    0 ≤ escrow kit level s m :=
  add_nonneg (mul_nonneg (by positivity) (Horizon.cash_nonneg _ e.one))
    (funds_nonneg _ _ e.rows e.unit)

end Track
end NR15.Gate
