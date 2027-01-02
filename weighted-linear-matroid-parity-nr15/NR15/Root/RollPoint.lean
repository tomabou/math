import NR15.Root.ReadBody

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

variable (sent : ∀ j ∈ w.via, rank y j < (Roll.large y).2 → sentry y (rank y j) ≠ 0)
include vs
theorem VistaAt.width : (localSize y i).1 ≤ w.width := by
  unfold localSize
  split
  · exact vs.small.2
  exact vs.large.le

theorem VistaAt.count : (localSize y i).2 ≤ (Roll.large y).2 := by
  unfold localSize
  split
  · exact vs.ctrl
  exact le_rfl

theorem VistaAt.prefix_of (u : j < (localSize y i).1) (d : rank y j < (Roll.large y).2) :
    rank y j < (localSize y i).2 := by
  unfold localSize at u ⊢
  split at u
  next e => rw [ite_eq_left e]; exact vs.inside _ u d
  next e => rw [ite_eq_right e]; exact d

include st s p₀ g₀ sent
theorem point (m : i ∈ w.pegs) (t : j ∈ w.via) (q : w.baseRow K f i j ≠ 0) :
    ∃ k < bodyLen z₀ y i, bodyDot box₀ i k = w.baseRow K f i j := by
  have n := (mem_Ico.mp t).1
  have l := ((Rack.support q).resolve_left (show j ≠ 0 by omega)).2.trans_le (vs.frame _ m)
  cases h : color z₀ i
  · have u : rank y j < (Roll.large y).2 := (vs.shade _ t).mpr (by
      have := shades s p₀ st m t q
      simp [h] at this
      exact this)
    have z := vs.unity _ t u _ m
    have b := sent _ t u
    refine ⟨rank y j,by simp [bodyLen,h,vs.prefix_of l u],?_⟩
    simpa [bodyDot,entry,h] using (read_out s st g₀ m b).trans z
  refine ⟨j,by simp [bodyLen,h,l],?_⟩
  simpa [bodyDot,entry,h] using (read_out s st g₀ m (show j ≠ 0 by omega))

end NR15.Root.Roll
