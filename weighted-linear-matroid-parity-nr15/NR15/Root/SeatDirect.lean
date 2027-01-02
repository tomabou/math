import NR15.Root.SeatEnter

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Seat
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Roll NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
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


variable {Z Z' : List (Net.Token I F)} {t t' : Net.Token I F}
    {H : PathList I F} {Y₀ : Cards I (PathList I F)} {Y₁ : Real I (PathList I F)}
    {Q₁ : Real I (Gate I F)} {M₁ : Set (I → F)} {l₀ : Section I F} {U₁ : List I}

variable {x : Desk} {y : Rows I F} {q₀ : Bool × ℤ}
local notation "venue" => rack x y q₀
local notation "posts" => Ico 2 (Prod.fst x)

variable (a₀ : Aligned x y)

variable {L L' : List (Section I F)} {A A' : Block I F}



open Schur
open NR15.Flag.Ordered.TF (emitted)
variable {B₀ : Wires.Result F} {C₀ : Wires.Flagged F} {P P₁ P₂ : Leads F}
  {i₀ : I} {ℓ : Lamp} {E : Sequence I F}

def join (p q : Leads F) : Leads F := (joined p.1 q.1,joined p.2 q.2)
def parallel (y : Wires.Result F) : Leads F := ((Wires.complete y).1,(Wires.restricted y).1)
def names (y : Wires.Result F) (j : ℕ) : Lamp :=
  ((Wires.complete y).2 j,Wires.palette y j,Wires.rates y j)

theorem join_at (p q : Leads F) (u : Bool) :
    chooseCode (join p q) u = joined (chooseCode p u) (chooseCode q u) := by
  cases u <;> rfl

theorem ahead (h : Guard a b C) (v : b ≤ i) (m : Mem F) :
    evaluate C m i = m i := by
  suffices ∀ n ≤ C.1, scan m (fun j y => write y (C.2 j)) n i = m i from this _ le_rfl
  intro n p
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,write,store_other _ _ ((h n p).2.trans_le v).ne']
    exact ih (by omega)

theorem address (h : Wires.Correct e χ price a E B₀) (less : ∀ j, e j < a)
    (m : j < E.length) : (names B₀ j).1 < Wires.next B₀ := by
  by_contra! v
  let b := fun k => if k = (names B₀ j).1 then (1:F) else 0
  have z := h.full b 0 (fun k _ => ite_eq_right
    (((less k).trans_le h.le).trans_le v).ne) j m (Set.mem_univ _)
  have y := ahead (C:=(Wires.complete B₀).1) h.total v b
  rw [zero_dotProduct,← show (names B₀ j).1 = (Wires.complete B₀).2 j from rfl,y] at z
  simp [b] at z

theorem secured (h : Wires.Correct e χ price a E B₀) (less : ∀ j, e j < a) :
    Safe e χ a (Wires.next B₀) (parallel B₀) := by
  refine ⟨less,h.le,?_⟩
  rintro (_|_)
  · exact h.total
  exact h.tiny

theorem output_lights (h : Wires.Correct e χ price a E B₀)
    (less : ∀ j, e j < a) (m : j < E.length) :
    Lights e χ price a (Wires.next B₀) (parallel B₀) (names B₀ j) E[j].1 := by
  refine ⟨address h less m,fun i t => Prod.ext (h.color j m i t) (h.cost j m i t),?_⟩
  rintro (_|_) g v u l
  · exact h.full v g (fun _ _ => u _ (by simp [Lit])) j m (Set.mem_univ _)
  exact h.dark v g (fun _ d => u _ (fun _ => d)) j m (l rfl)

end NR15.Root.Seat
