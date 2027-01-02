import NR15.Root.RollPoint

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

def check (x : Lens F) (i n : ℕ) :=
  scan (decide (headDot x i ≠ 0)) (fun j u => u || !(decide (bodyDot x i j = 0))) n

def prior (x : Lens F) (i : ℕ) : Index.Device F :=
  device (color x.1 i) 0 (localSize x.2.1 i).1 (headDot x i)
    (tab 0 (bodyLen x.1 x.2.1 i) (bodyDot x i))

def look (x : Lens F) (i : ℕ) :=
  (check x i (bodyLen x.1 x.2.1 i),prior x i)

theorem checked {x : Lens F} :
    check x i n = true ↔ headDot x i ≠ 0 ∨ ∃ j < n, bodyDot x i j ≠ 0 := by
  induction n with
  | zero => simp [check,scan]
  | succ n h =>
    rw [check,scan,← check]
    simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,h]
    constructor
    · rintro ((m|⟨k,l,d⟩)|u)
      · exact .inl m
      · exact .inr ⟨k,Nat.lt_succ_of_lt l,d⟩
      exact .inr ⟨_,Nat.lt_succ_self _,u⟩
    rintro (u|⟨k,l,d⟩)
    · exact .inl (.inl u)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|l
    · exact .inr d
    exact .inl (.inr ⟨k,l,d⟩)

include st s vs p₀ g₀ sent
theorem present (m : i ∈ w.pegs) :
    (look box₀ i).1 = true ↔ i ∈ w.named K f := by
  have h : headDot box₀ i = w.baseRow K f i 0 := by
    change Δ.1 (wire z₀ i).1 = _
    rw [st.wire,g₀.base _ m]
  refine checked.trans ?_
  rw [h]
  constructor
  · rintro (u|⟨k,_,u⟩)
    · exact Rack.ordinary m u
    exact Rack.ordinary m (read_zero s st g₀ m (j:=entry y k (paint i)) u).2
  intro d
  obtain ⟨j,_,q⟩ := (mem_filter.mp d).2
  rcases Rack.support q with rfl | ⟨t,_⟩
  · exact .inl q
  obtain ⟨k,l,e⟩ := point s p₀ st vs g₀ sent m t q
  exact .inr ⟨k,l,by rwa [e]⟩

end NR15.Root.Roll
