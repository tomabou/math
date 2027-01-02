import NR15.Root.TaxCommit
import NR15.Root.TaxJob

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Tax
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}


open Fare
variable {g Q₀ Y₀ H₁ W₀ W₁ : ℕ} {U₁ : Finset I} {c₁ : ∀ i, Y i}

variable {s₁ : Phase.Pair F} {thin₁ sum₁ bill₁ : ℕ}
    {p₃ q₃ p₄ q₄ L₀ : ℕ} {u₄ u₅ u₆ : Place (Axis I Y) F}
    {J₁ : Job F (TF.Request F) (Loom.Package F)}
open Gallery

variable (basis : Fare.Basis N Q₀ R g G H₁ ε)
    (settings : Phase.Settings N R g ε v H₀)
    (nc : NoCycle (remaining M o o ∅) rank o o)
    (st : Stage M W U V₀ o a c rank γ id v N Q₀ R g G H₁ L₀ ε H₀ s₀ h u₄ u cache
      p₃ q₃ thin sum bill W₀)

variable {t₀ : ℕ} {P₀ : Finset ℕ}
    (sound : TF.Sound F J₁)
    (fund : 4*black v ≤ Q₀)

variable (pe : Pending M W U o a rank γ id v N Q₀ R g G H₁ δ s₀ h u₄ u u₁ cache cache'
    p₃ q₃ p₀ q₀ W₀ J₁ P₀ j₀ rep m n t₀)
include settings st pe

local notation "jp" => Band.kit N Q₀ G H₁
local notation "start" => run v jp R g s₀ u₄ u cache p₃ q₃
local notation "win₀" => Haul.pace jp (chamber v s₀) u₄ u₁ p₀ q₀ cache'
local notation "out" => (Haul.pulse win₀ t₀ false rep,p₃,q₃)

omit st in
theorem Pending.warm (e : n+N ≤ l) : (Tax.warm δ J₁).Runs (start true) out l := by
  have r : 2*total v + 1 ≤ N := settings.room
  exact ⟨(start true,chamber v s₀),⟨rfl,rfl,r.trans (by omega)⟩,
    (((Haul.bundle jp (Cargo.panel u₄.c) (chamber v s₀),cache),u.c),p₃,q₃),⟨rfl,by omega⟩,
    (Drive.scan δ J₁ 5).mono pe.runs (by omega)⟩

theorem Pending.halt (q : j₀ = 0) :
    (advance δ J₁).Runs (start true) (start false) (n+N) := by
  have a : won (start true,out) = false := by
    change decide (0 < Haul.decision rep) = false
    rw [Drive.correct pe.path st.clear pe.reply,q]
    rfl
  refine ⟨(start true,out),⟨rfl,pe.warm settings le_rfl⟩,?_⟩
  simp only [Job.toggle,a,Bool.false_eq_true,if_false]
  exact ⟨rfl,(Drive.scan δ J₁ 5).pos pe.runs |>.trans_le (Nat.le_add_right ..)⟩

variable {ca₁ : Cache F}
theorem Pending.advance (q : 0 < j₀)
    (w : (Gallery.next δ 5 J₁).Runs
        (main jp v s₀ R g u₄ u₁ cache' (p₃+p₀) (q₃+q₀) rep)
        (Tax.value s₁ u₅ u₆ ca₁ p₄ q₄) l) :
    (Tax.advance δ J₁).Runs (start true) (run v jp R g s₁ u₅ u₆ ca₁ p₄ q₄ true) (n+N+l) := by
  have a : won (start true,out) = true := by
    change decide (0 < Haul.decision rep) = true
    rw [Drive.correct pe.path st.clear pe.reply]
    exact decide_eq_true q
  refine ⟨(start true,out),⟨rfl,pe.warm settings (Nat.le_add_right ..)⟩,?_⟩
  simp only [Job.toggle,a,if_true]
  exact ⟨((start true,out),Tax.value s₁ u₅ u₆ ca₁ p₄ q₄),
    ⟨rfl,(Gallery.next δ 5 J₁).mono w (Nat.le_add_left ..)⟩,rfl,by
      have := (Drive.scan δ J₁ 5).pos pe.runs;omega⟩

end NR15.Root.Board.Tax
