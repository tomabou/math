import NR15.Root.Presence

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}

variable (store₀ : Stored K owner e χ v₁) (token : ∀ i, f₁ (e i) = f i)
  (rd : Reading pre a b w.wire w.pegs w.vec e χ)
  (s : Framed w) (s₁ : Stars K owner) (p₀ : Painted w K f χ price b)

variable {z₀ : Strip} {y : Vista} (st : StripAt w z₀) (vs : VistaAt w K f y)
    (g₀ : Gauged w K f Δ)
local notation "box₀" => ((z₀,y,Δ) : Lens F)
local notation "paint" => color z₀
local notation "cell₀" => localSize y

variable (sent : ∀ j ∈ w.via, rank y j < (large y).2 → sentry y (rank y j) ≠ 0)
local notation "dim" => bodyLen z₀ y

abbrev Stamp (F : Type) := Bool × Index.Device F
abbrev Forms (F : Type) := Mem (Stamp F)

def horizon (x : Lens F × ℕ) := bodyLen x.1.1 x.1.2.1 x.2

theorem quick_look :
    Quick F (horizon (F:=F)) (fun x => look x.1 x.2) := by
  have n : Fixed F (horizon (F:=F)) := by circuit
  have a : Quick F (horizon (F:=F)) (fun x => check x.1 x.2 (horizon x)) := by
    have b : ∀ x : Lens F × ℕ, decide (headDot x.1 x.2 ≠ 0) =
        !(decide (headDot x.1 x.2 = 0)) := by intro x; simp
    unfold check
    simp only [b]
    exact payScan n (by circuit)
      (show Fixed F (fun x : ((Lens F × ℕ) × ℕ) × Bool =>
        x.2 || !(decide (bodyDot x.1.1.1 x.1.1.2 x.1.2 = 0))) by circuit)
      (Quick.unit _) (fun _ => by simp)
  have d := Index.tabQuick n
    (show Fixed F (fun _ : Lens F × ℕ => (0:F)) by circuit)
    (show Fixed F (fun x : (Lens F × ℕ) × ℕ => bodyDot x.1.1 x.1.2 x.2) by circuit)
  exact a.pair ((Quick.fixed _ (by circuit)).pair
    ((Quick.fixed _ (by circuit)).pair ((Quick.fixed _ (by circuit)).pair
      ((Quick.fixed _ (by circuit)).pair d))))

end NR15.Root.Roll
