import NR15.Root.RollShift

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


def stamp (z : Strip) (d : Forms F) := tab false (size z) (idle z d)
def ticks (z : Strip) (d : Forms F) := tab false (size z) (member z d)
def links (z : Strip) (d : Forms F) := tab 0 (size z) (assign z d)
def heads (z : Strip) (d : Forms F) := Stack.takeIf (chief z d) (size z,id) (size z)

def schema (z : Strip) (y : Vista) (d : Forms F) (t : Size) : Schema :=
  (t.1,t.2,rank y,tab 0 (large y).2 id,ticks z d,stamp z d)

def seat (z : Strip) (y : Vista) (d : Forms F) (i : ℕ) : Index.Blank F :=
  (schema z y d (localSize y i),(d i).2)

def seats (z : Strip) (y : Vista) (d : Forms F) := tab
  (schema z y d (large y),(absent F).2) (size z) (seat z y d)

def fence (z : Strip) (d : Forms F) :=
  scan 0 (fun i u => if member z d i then i else u)

theorem fence_ok (z : Strip) (d : Forms F) (n : ℕ) :
    fence z d n = ((range n).filter (fun i => member z d i = true)).sup id := by
  induction n with
  | zero => simp [fence,scan]
  | succ n ih =>
    rw [range_add_one,filter_insert, fence,scan,← fence,ih]
    split
    · rw [sup_insert]
      exact (sup_eq_left.mpr (Finset.sup_le fun i m => (mem_range.mp
        (mem_filter.mp m).1).le)).symm
    rfl

include s st vs p₀ g₀ sent

theorem stamp_eq : stamp z₀ pages = idle z₀ pages := by
  funext i
  by_cases t : i < size z₀
  · exact tab_in _ _ t
  rw [stamp,tab_out _ _ (le_of_not_gt t)]
  rw [size_eq st] at t
  exact ((idle_shown s p₀ st vs g₀ sent).quiet _ (le_of_not_gt t)).symm

theorem ticks_at : ticks z₀ pages i = true ↔ i ∈ ids := by
  by_cases t : i < size z₀
  · rw [ticks,tab_in _ _ t,member_at s p₀ st vs g₀ sent]
  rw [ticks,tab_out _ _ (le_of_not_gt t),Bool.false_eq_true]
  rw [size_eq st] at t
  exact (iff_false_intro (fun h =>
    t (s.bounded _ (Rack.peg (mem_inter.mp h).2)).2)).symm

theorem links_at : Index.seed (links z₀ pages) i = (vf).link i := by
  by_cases t : i < size z₀
  · simpa only [links,Index.seed,tab_in _ _ t] using assign_at s p₀ st vs g₀ sent (i:=i)
  have e : i ∉ w.named K f := by
    rw [size_eq st] at t
    exact fun h => t (s.bounded _ (Rack.peg h)).2
  simp [Index.seed,links,tab,t,Rack.sheet,Rack.index,e]

end NR15.Root.Roll
