import NR15.Root.Mail

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable {H₀ : Mem (Wires.Principal F)} {Z₀ : Wires.Flagged F}
    {q₀ : I → I → F} {z₁ : Wires.Formula F}

open DNS DNS.RangeCheck
variable {g₁ : DNS.Stack} {E₀ : Mem DNS.Stack}

variable {u₀ : Wires.Principal F} {q₁ : I → F}
open NR15.Flag.Ordered.TF (Priority)

variable {B₁ B₂ B₃ : Finset I} {P₀ : Net.Plan} {D₁ : Stages I F}
    {j₀ : I} {Y₀ : Sequence I F}
open Matrix Module

open NR15.DP
variable {A₁ : Columns F} {P₂ : Finset ℕ} {D₂ : ℕ → I → F}

variable {W₀ : Stages I F} {h₀ : Finset ℕ}
    {X₀ : List (Net.Token I F)} {Z₂ : Net.Deck I F}
    {u₂ : ℕ → ℕ}


variable {ids : DNS.Stack} {W₁ : DNS.Book} {E₁ : Mem DNS.Stack}

abbrev Mailbox := Mem DNS.Stack × DNS.Stack

def collect (v : Mailbox) (j : ℕ) := v.1 (v.2.2 j)

def collectOne : Row ((Mailbox × ℕ) × DNS.Book) DNS.Book :=
  fun z y t => y = learn z.2 (collect z.1.1 z.1.2) (collect z.1.1 z.1.2).1 ∧
    1+(collect z.1.1 z.1.2).1 ≤ t

theorem pay_collect (F : Type) [Field F] [DecidableEq F] : Bill F collectOne := by
  apply Bill.uniform
  intro I a b T h
  let f := fun w : (((Mailbox × ℕ) × DNS.Book) × ℕ) × DNS.Book =>
    Index.put w.2 ((collect w.1.1.1.1 w.1.1.1.2).2 w.1.2)
  have v := fun i => (h i).2
  exact (DNS.payScan (n:=fun x => (collect x.1.1 x.1.2).1) (s:=Prod.snd)
    (a:=a) (by circuit) (by circuit) (show Fixed F f by unfold f; circuit)
    (fun i => le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) (v i))
    (fun i => le_trans (le_add_of_nonneg_left zero_le_one) (v i))).congr
      (fun i => (h i).1.symm)

theorem paid_line {ι : Type*} {A : ι → Mailbox} {t : ι → ℝ} (a : Budget t)
    (p : ∀ i, ((∑ j ∈ range (A i).2.1, ((collect (A i) j).1+1):ℕ) : ℝ) ≤ t i) :
    Paid F A (fun i => lineOf (A i).1 (A i).2) t := by
  have g := pay_pass (n:=fun z : Mailbox => z.2.1)
    (start:=fun _ => Book.zero) (by circuit) (by circuit) (pay_collect F)
  suffices ∀ i, Pass (fun z : Mailbox => z.2.1) (fun _ => Book.zero) collectOne (A i)
      (deliverAll (A i).1 (A i).2 (A i).2.1) (t i) from (g.paid this).fst
  intro i
  refine ⟨a i, deliverAll (A i).1 (A i).2, fun j => 1+((collect (A i) j).1 : ℝ),
    rfl,rfl, fun j _ => ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),rfl,le_rfl⟩,?_⟩
  simpa only [Nat.cast_sum,Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)] using p i

end NR15.Root.Loom
