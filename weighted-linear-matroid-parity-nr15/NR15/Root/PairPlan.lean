import NR15.Root.RollInstall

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


local notation "pos₀" => links z₀ pages
local notation "idle₀" => stamp z₀ pages
local notation "blue₀" => seats z₀ y pages
local notation "heads₀" => heads z₀ pages
local notation "sch" => schema z₀ y pages
local notation "σ" => schema z₀ y pages (large y)
local notation "τ" => schema z₀ y pages (small y)

structure GradedView (w : Rack I F) (K : Matrix I I F) (f : I → F) (t : Size) : Prop where
  steps : ∃ v : ℕ → ℕ,
    (∀ i ∈ w.X K f, i < t.1 → v i < 2*t.2+1) ∧
    (∀ i ∈ w.X K f, i < t.1 → ∀ j ∈ w.X K f, w.baseRow K f i j ≠ 0 →
      j < i ∧ v j < v i)

structure ClosePlan (w : Rack I F) (t : Size) (J : Net.Plan) : Prop where
  numbered : ∀ u ∈ J, u.1 ∈ w.via ∧ u.2 = w.ptr u.1
  present : ∀ u ∈ J, w.root u.1 < t.1 ∧ w.first u.1 ≤ t.1 ∧ w.first u.2 ≤ t.1

structure PairPlan (w : Rack I F) (K : Matrix I I F) (f : I → F)
    (y : Vista) (J₁ J₂ : Net.Plan) : Prop where
  large : GradedView w K f (Roll.large y)
  small : GradedView w K f (Roll.small y)
  first : ClosePlan w (Roll.large y) J₁
  second : ClosePlan w (Roll.small y) J₂
  outer : Outer w
  before : ∀ a ∈ J₂, ∀ b ∈ J₁, b.1 < a.2 ∧ b.2 < a.2

variable {t₀ : Size} (outer : Outer w)
theorem GradedView.along (z : GradedView w K f t₀) :
    ∃ v, Index.Grades ids (sch t₀) (vf).cols v :=
  let ⟨v,h,p⟩ := z.steps
  ⟨v,h,p⟩

include s
theorem warm (p : w.first i ≤ t₀.1) :
    Index.Hot ids spare (sch t₀) ((vf).cols i) := by
  intro d j t q
  have b := (s.bounded _ (ori t)).1
  exact ((Rack.support q).resolve_left (by omega)).2.trans_le p

include outer
theorem ClosePlan.lineup (z : ClosePlan w t₀ J) :
    Index.Lineup ids spare (sch t₀) (vf) J := by
  intro x m
  obtain ⟨a,e⟩ := z.numbered _ m
  obtain ⟨d,u,v⟩ := z.present _ m
  have i := s.inside a
  have j := s.pointer _ a
  have h (t : x.1 ∈ w.named K f) : (vf).link x.1 < t₀.1 := (Rack.link t).trans_lt d
  refine ⟨⟨h,(s.bounded _ i).2,fun q => ⟨warm s u,.inl (h q)⟩⟩,?_,fun q => ⟨warm s v,.inr ?_⟩⟩
  · rw [e]; exact (s.bounded _ j).2
  refine ⟨(Rack.link q).trans (s.lone _ (Rack.peg q) ?_),(Booth.top s).trans ?_⟩
  all_goals rw [e]; exact outer _ a

omit outer
variable (w₀ : PairPlan w K f y J₁ J₂)
include s vs w₀
theorem pair : Index.Itinerary ids spare σ τ (vf) J₁ J₂ := by
  refine ⟨w₀.first.lineup s w₀.outer,w₀.second.lineup s w₀.outer,crop vs,
    ⟨?_,w₀.small.along,?_⟩,w₀.before⟩
  · intro i m n
    exact warm s ((s.starts _ (Rack.peg m)).2.2.trans n.le)
  exact vs.small.2.trans (by change w.width ≤ 2*w.width; omega)

include st p₀ g₀ sent
theorem equip (p : Issued ids spare (vf)) (v : w.free ≤ n) (h₀ : n < 2^h) :
    Index.Equipment n h ids spare (vf) σ pos₀ (intervals y) heads₀ blue₀ := by
  have z : w.width ≤ w.free := by unfold Rack.free; omega
  exact ⟨p,w₀.large.along,stripes s p₀ st vs g₀ sent (z.trans_lt (v.trans_lt h₀)),
    installed s p₀ st vs g₀ sent,fun _ _ => links_at s p₀ st vs g₀ sent,v,h₀⟩

end NR15.Root.Roll
