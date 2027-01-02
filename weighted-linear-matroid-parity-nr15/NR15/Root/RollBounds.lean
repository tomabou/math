import NR15.Root.RollFees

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

set_option maxHeartbeats 1500000
def units (n r p d : ℕ) := (n+1)*(d+1) + (p+1)*(r+1)

variable {N B₁ P D₁ : ℕ} {y : Vista}

structure Sizes (y : Vista) (N B P D : ℕ) : Prop where
  tall : (large y).1 ≤ N + 2
  thick : (large y).2 ≤ 2*B+2
  low : (small y).1 ≤ P + 3
  thin : (small y).2 ≤ 2*D+2

theorem list_cost (c : Sizes y N B₁ P D₁) :
    listCost y N B₁ P D₁ ≤ 12 * units N B₁ P D₁ := by
  obtain ⟨a,b,c,d⟩ := c
  unfold listCost
  refine le_trans (b:=N*(2*(2*D₁+2)+1) + P*(2*(2*B₁+2)) +
    (B₁*(P+3) + D₁*(N+2))) (by gcongr) ?_
  unfold units
  ring_nf
  omega

def act (h p d i w c : ℕ) := 44*((h+1)*(2*c+3))*p + ((h+1)*(3*w+1))*(2*d)
    + 2*((h+1)*(2*c+3))*i

theorem act_le {w c : ℕ} (q : w ≤ N + 3) (u : c ≤ 2*B₁+2)
    (s : i ≤ P) :
    act h P D₁ i w c ≤ 512*(h+1)*units N B₁ P D₁ := by
  refine le_trans (b:=act h P D₁ P (N+3) (2*B₁+2)) ?_ ?_
  · unfold act; gcongr
  unfold act units
  ring_nf
  omega

theorem issue_cost {σ₀ τ₀ : Schema} (m : n ≤ 8*(N+1)) (i₀ : i ≤ P) (j₀ : j ≤ N)
    (v : Index.width σ₀ ≤ N + 3) (w : Index.width τ₀ ≤ P+3)
    (a : Index.count σ₀ ≤ 2*B₁+2) (b : Index.count τ₀ ≤ 2*D₁+2) (r : P ≤ N) :
    issueCost h n 0 σ₀ τ₀ N B₁ P D₁ i j ≤
      1100*(h+1)*units N B₁ P D₁ := by
  have z := act_le (D₁:=D₁) (h:=h) v a i₀
  have u := act_le (D₁:=B₁) (h:=h) w b j₀
  rw [show units P D₁ N B₁ = units N B₁ P D₁ by unfold units; rw [add_comm]] at u
  change 3 + n + (h+1)*0 + act h P D₁ i (Index.width σ₀) (Index.count σ₀) +
    act h N B₁ j (Index.width τ₀) (Index.count τ₀) + sendCost N D₁ (i+j) ≤ _
  have aux : 3 + n + sendCost N D₁ (i+j) ≤ 76 * (h+1) * units N B₁ P D₁ := by
    unfold sendCost units
    ring_nf
    omega
  rw [show 1100*(h+1)*units N B₁ P D₁ =
      512*(h+1)*units N B₁ P D₁ + 512*(h+1)*units N B₁ P D₁ +
      76*(h+1)*units N B₁ P D₁ by ring,mul_zero]
  omega

end NR15.Root.Roll
