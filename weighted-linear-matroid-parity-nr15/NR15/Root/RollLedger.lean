import NR15.Root.RollSchema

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

include s st vs p₀ g₀ sent

theorem heads_eq : Stack.Lists heads₀ (vf).lead := by
  have u : Stack.Lists (size z₀,id) (range (size z₀)) := by
    simp [Stack.Lists,RangeCheck.support]
  have h : ((range (size z₀)).filter fun i => chief z₀ pages i) = (vf).lead := by
    ext i
    rw [mem_filter,mem_range,chief_at s p₀ st vs g₀ sent,size_eq st]
    refine and_iff_right_of_imp fun m => ?_
    have t := (s.heads (K:=K) (f:=f)).leaders_iff.mp m
    exact (s.bounded _ (Rack.peg t.1)).2
  rw [←h]
  exact Chain.take_lists u _

theorem end_at : fence z₀ pages (size z₀) + 1 = ceiling ids := by
  rw [fence_ok,ceiling]
  congr 2
  ext i
  rw [mem_filter,mem_range,member_at s p₀ st vs g₀ sent,size_eq st]
  exact and_iff_right_of_imp (fun m => (s.bounded _ (Rack.peg (mem_inter.mp m).2)).2)

theorem marked_at : idle₀ i = true ↔ i ∈ spare := by
  rw [stamp_eq s p₀ st vs g₀ sent,idle_at s p₀ st vs g₀ sent]

theorem marked : Index.Shown spare (vf) idle₀ := by
  rw [stamp_eq s p₀ st vs g₀ sent]
  exact idle_shown s p₀ st vs g₀ sent

theorem lead_at (q : i ∈ (vf).lead) :
    i ∈ w.pegs ∧ blue₀ i = (sch (cell₀ i), prior box₀ i) := by
  have t : i ∈ w.named K f ∧ (vf).link i = i :=
    (s.heads (K:=K) (f:=f)).leaders_iff.mp q
  have h := Rack.peg t.1
  have n := (s.bounded _ h).2
  refine ⟨h,?_⟩
  have v : w.root i = i := (Rack.link t.1).symm.trans t.2
  rw [seats,tab_in _ _ ((size_eq st).symm ▸ n : i < size z₀),seat,formed s st h v]
  rfl

omit s p₀ g₀ sent st in
theorem crop : Index.Crop σ τ :=
  ⟨vs.small.2.trans_eq vs.large.symm,vs.small.1,vs.ctrl,rfl,vs.inside,rfl,fun _ => rfl⟩

omit s p₀ g₀ sent st in
theorem personal : Index.Crop σ (sch (cell₀ i)) := by
  unfold localSize
  split
  · exact crop vs
  exact ⟨le_rfl,lt_of_lt_of_le vs.small.1 (vs.small.2.trans_eq vs.large.symm),le_rfl,rfl,
    fun _ _ => id,rfl,fun _ => rfl⟩

end NR15.Root.Roll
