import NR15.Root.RollForms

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

def size (z : Strip) := 2*len z
def opened (z : Strip) (d : Forms F) (i : ℕ) := used z i && (d (root z i)).1
def idle (z : Strip) (d : Forms F) (i : ℕ) := used z i && !(d (root z i)).1
def chief (z : Strip) (d : Forms F) (i : ℕ) := opened z d i && decide (root z i = i)
def member (z : Strip) (d : Forms F) (i : ℕ) :=
  (decide (1 < i) && decide (i < len z)) && opened z d i
def assign (z : Strip) (d : Forms F) (i : ℕ) := if opened z d i then root z i + 1 else 0
def make (x : Lens F) := forms x (size x.1)
local notation "pages" => make box₀

include st in
theorem size_eq : size z₀ = w.free := congrArg (2 * ·) st.len

include s st
theorem formed (m : i ∈ w.pegs) (u : w.root i = i) :
    pages i = look box₀ i := by
  have p : mark z₀ i = true := by simp [mark,(st.used _).mpr m,st.root _ m,u]
  have q : i < size z₀ := (s.bounded _ m).2.trans_eq (size_eq st).symm
  change forms box₀ (size z₀) i = _
  rw [forms,tab_in _ _ q,issue,ite_eq_left p]

include vs p₀ g₀ sent

theorem opened_at : opened z₀ pages i = true ↔ i ∈ w.named K f := by
  rw [opened,Bool.and_eq_true,st.used]
  by_cases m : i ∈ w.pegs
  · have x := s.root.mem _ m
    rw [and_iff_right m,st.root _ m,formed s st x (s.root.fixed _ m),
      present s p₀ st vs g₀ sent x]
    constructor
    · intro q
      obtain ⟨j,_,d⟩ := (mem_filter.mp q).2
      have z : w.baseRow K f (w.root i) j = w.baseRow K f i j := by
        obtain ⟨v,t⟩ := s.copy _ m
        simp only [Rack.baseRow,v,t]
      exact Rack.ordinary m (j:=j) (by rwa [← z])
    intro q
    rw [← Rack.link q]
    exact s.heads.mem _ q
  exact iff_of_false (fun t => m t.1) (fun t => m (Rack.peg t))

end NR15.Root.Roll
