import NR15.Init.Ready

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)


def pool (M : Model R V A) (T : Caps) (f : ℕ → ℕ) :=
  ∑ i ∈ entitled M T M.tickets, f i

def within (J : Zone D X) (f : ℕ → ℕ) (i : ℕ) := if J.on i then f i else 0
def deposits (J : Zone D X) (T : Caps) := pool M T (privateFee J)
def cards (J : Zone D X) (T : Caps) := pool M T J.fee
def loads (J : Zone D X) (T : Caps) := pool M T (within J fun i => loadCost J i*M.scale)
def fixedCost (M : Model R V A) := M.tickets*M.scale
def overhead (J : Zone D X) (T : Caps) :=
  128*fixedCost M + 514*cards J T + 12*deposits J T + 3*loads J T

theorem pool_add (f h : ℕ → ℕ) : pool M T (fun i => f i + h i) = pool M T f + pool M T h :=
  sum_add_distrib

theorem pool_mul (k : ℕ) (f : ℕ → ℕ) : pool M T (fun i => k*f i) = k*pool M T f :=
  (mul_sum ..).symm

theorem pool_mono {f h : ℕ → ℕ} (a : ∀ i, f i ≤ h i) :
    pool M T f ≤ pool M T h := sum_le_sum fun i _ => a i

theorem within_pool (J : Zone D X) (T : Caps) (f : ℕ → ℕ) :
    pool M T (within J f) = ∑ i ∈ admissible J T, f i := by
  have s : (entitled M T M.tickets).filter J.on = admissible J T := by
    ext i; simp [entitled,admissible,and_assoc,and_left_comm,and_comm]
  unfold pool within
  rw [← sum_filter,s]

theorem funded (J : Zone D X) (T : Caps) :
    deposits J T = ∑ i ∈ admissible J T, D.fee i := within_pool J T _

theorem remainder_le (J : Zone D X) (T : Caps) (l : Log F) :
    remainder J T l ≤ 3*deposits J T := by
  rw [funded,mul_sum]
  exact sum_le_sum_of_subset sdiff_subset

theorem reserve_le (J : Zone D X) (T : Caps) (G : Finset ℕ) :
    reserveHot J T G ≤ loads J T := by
  rw [loads,within_pool];exact sum_le_sum_of_subset sdiff_subset

theorem savings_le (J : Zone D X) (T : Caps) (idx : Back.Index F) :
    savings J T idx ≤ cards J T + 64*fixedCost M := by
  apply (Line.savings_le J T idx).trans
  unfold reserveFee spot cards pool entitled fixedCost
  rw [sum_add_distrib,← sum_filter,sum_const,card_range,smul_eq_mul]
  exact Nat.add_le_add_left (by rw [Nat.mul_left_comm M.tickets 64]) _

theorem outstanding_le (J : Zone D X) (T : Caps) (idx : Back.Index F) :
    Pass.outstanding J T idx ≤ deposits J T :=
  sum_le_sum_of_subset fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

theorem score_eq (J : Zone D X) (T : Caps) :
    pool M T (score J) = 256*cards J T + 4*deposits J T := by
  unfold score
  rw [pool_add,pool_mul,pool_mul];rfl

end Wire
end NR15.WP
