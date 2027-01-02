import NR15.Root.RollMasks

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

local notation "pages" => make box₀
local notation "vf" => Rack.sheet w K f
local notation "ids" => Rack.X w K f
local notation "spare" => Rack.D w K f
local notation "visible" => Rack.named w K f
include s st vs p₀ g₀ sent

theorem idle_at : idle z₀ pages i = true ↔ i ∈ spare := by
  rw [Rack.D,mem_sdiff,←opened_at s p₀ st vs g₀ sent,idle,opened]
  simp only [Bool.and_eq_true,st.used,Bool.not_eq_true',←Bool.not_eq_true]
  tauto

theorem member_at : member z₀ pages i = true ↔ i ∈ ids := by
  simp only [member,Bool.and_eq_true,decide_eq_true_eq,st.len,opened_at s p₀ st vs g₀ sent,
    Rack.X,Rack.via,mem_inter,mem_Ico]
  rfl

theorem chief_at : chief z₀ pages i = true ↔ i ∈ (vf).lead := by
  rw [chief,Bool.and_eq_true,decide_eq_true_eq,opened_at s p₀ st vs g₀ sent,Sheet.lead]
  change _ ↔ i ∈ leaders (w.named K f) (vf).link
  rw [
    (s.heads (K:=K) (f:=f)).leaders_iff]
  refine and_congr_right fun m => ?_
  rw [Rack.link m,st.root _ (Rack.peg m)]

theorem assign_at : Index.seed (assign z₀ pages) i = (vf).link i := by
  rw [Index.seed,assign]
  by_cases m : i ∈ w.named K f
  · rw [ite_eq_left ((opened_at s p₀ st vs g₀ sent).mpr m),Rack.link m,st.root _ (Rack.peg m)]
    simp
  rw [ite_eq_right (mt (opened_at s p₀ st vs g₀ sent).mp m)]
  change i = (if i ∈ w.named K f then w.root i else i)
  exact (ite_eq_right m).symm

theorem idle_shown : Index.Shown spare (vf) (idle z₀ pages) := by
  refine ⟨fun _ m => (idle_at s p₀ st vs g₀ sent).mpr m,?_,
    fun _ m => (s.bounded _ (Rack.occ m)).2,?_⟩
  · intro i m
    exact Bool.eq_false_iff.mpr (fun h => (mem_sdiff.mp
      ((idle_at s p₀ st vs g₀ sent).mp h)).2 m)
  intro i m
  exact Bool.eq_false_iff.mpr (fun h => m.not_gt
    (s.bounded _ (Rack.occ ((idle_at s p₀ st vs g₀ sent).mp h))).2)

end NR15.Root.Roll
