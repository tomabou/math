import NR15.Tier.OAReply
/-! In a second-kind section a single axis with its selected arm
is the whole local response. A zero-gate circuit suffices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run RangeCheck
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

def singleton (k : ℕ) : Stack := (1,store (fun _ => 0) 0 k)
def blank (F : Type) [Field F] : Wires.Code F :=
  (0,fun _ => (0,0,0,0))
def unit (F : Type) [Field F] (i j : ℕ) (b : Bool) : Local F :=
  ((((blank F,store (fun _ => 0) 0 i),blank F),
    (1,store (fun _ => false) 0 b,fun _ => 0),
    (if b then singleton 0 else Stack.zero),0),
    store (fun _ => Stack.zero) 0 (singleton j))
def atom (F : Type) [Field F] (i j : I) : Sequence I F := [(axis F i,{i,j})]

theorem singleton_lists (k) : Stack.Lists (singleton k) {k} := by
  simp [Stack.Lists,singleton,support,range_one]

theorem unit_sent (u : UnitStar h i S) (m : j ∈ S) (n : j ≠ i) :
    Sent e h χ S (atom F i j) (unit F (e i) (e j) (χ i)) := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · intro k z
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z)
    have a : Wires.touched h {i,j} = {j} := by
      simp [Wires.touched,filter_insert,filter_singleton,u.1,(u.2 j).mp m,n.symm]
    simp [atom,unit,arms,a,singleton_lists]
  · intro k z
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z)
    exact insert_subset u.mem (singleton_subset_iff.mpr m)
  · intro k z l t
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z)
    obtain rfl : l = i := by by_contra a; simp [atom,axis,a,Ne.symm a] at t
    simp [unit,Wires.palette]
  · cases χ i <;>
      simp [unit,Wires.black,Wires.len,Wires.palette,range_one,filter_singleton,
        Stack.Lists,singleton,support,Stack.zero]
  · intro a g b k z _
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z)
    simp [unit,Wires.complete,Wires.evaluate,NR53.scan,blank,atom,b i u.mem]
  intro a g b k z w
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z)
  have v : χ i = true := by simpa [unit,Wires.palette] using w
  simp [unit,Wires.restricted,Wires.evaluate,NR53.scan,blank,atom,b i ⟨u.mem,v⟩]

theorem unit_bound {Z₀ : ℝ} (z : 0 ≤ Z₀) (e : I → ℕ)
    (u : UnitStar h i S) (m : j ∈ S) (n : j ≠ i) (χ : I → Bool) :
    Bound (unit F (e i) (e j) (χ i)) Z₀ #S #(dark χ S) (2 * #(dark χ S) + 2) := by
  have a : Rows (F:=F) S (atom F i j) := by
    simpa [secondRow,atom] using Rows.one (F:=F) u.mem (some (j,∅))
  refine ⟨card_pos.mpr ⟨i,u.mem⟩,red_size (unit_sent u m n) a,?_,?_,fun _ => ?_⟩
  · intro k p
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ p)
    simp [unit,singleton]
  all_goals simp only [unit,Wires.complete,Wires.restricted,blank,Nat.cast_zero]; positivity

end NR15.Tier.OA
