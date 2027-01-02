import NR15.Root.Strip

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

include st s g₀
theorem read_zero (m : i ∈ w.pegs) (q : raw box₀ i j ≠ 0) :
    j ∈ w.via ∧ w.baseRow K f i j ≠ 0 := by
  change (if decide (1 < j) && decide (j < low z₀ i) then lineDot Δ (wire z₀ i) (wire z₀ (ptr z₀ j)) else 0) ≠ 0 at q
  split at q
  next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,st.low _ m] at h
    have e : j ∈ w.via := mem_Ico.mpr ⟨h.1,h.2.trans_le (s.starts _ m).2.1⟩
    rw [st.wire,st.ptr _ e,g₀.via _ m _ e h.2] at q
    exact ⟨e,q⟩
  exact (q rfl).elim

theorem read_out (m : i ∈ w.pegs) (t : j ≠ 0) :
    raw box₀ i j = w.baseRow K f i j := by
  by_cases u : j ∈ w.via ∧ j < w.first i
  · have lo : 1 < j := (mem_Ico.mp u.1).1
    simp [raw,lo,st.wire,st.ptr _ u.1,st.low _ m,u.2,g₀.via _ m _ u.1 u.2]
  have v : w.baseRow K f i j = 0 :=
    by_contra fun d => u ((Rack.support d).resolve_left t)
  rw [v]
  exact by_contra fun d => (read_zero s st g₀ m d).2 v

omit g₀ in
include p₀ in
theorem shades (m : i ∈ w.pegs) (t : j ∈ w.via) (q : w.baseRow K f i j ≠ 0) :
    color z₀ i = !(w.wire (w.ptr j)).2.1 := by
  have u := congrArg Prod.fst (p₀.contact s m q)
  have h := (mem_Ico.mp t).1
  simpa [color,st.wire,terms,Rack.line,Rack.revTone,show j ≠ 0 by omega] using u

end NR15.Root.Roll
