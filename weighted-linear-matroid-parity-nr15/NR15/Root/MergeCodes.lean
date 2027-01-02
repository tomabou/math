import NR15.Root.LabelPay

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

def chain (D C : Wires.Code F) (n : ℕ) :=
  scan D (fun i t => put t (C.2 i)) n

def joined (D C : Wires.Code F) := chain D C C.1

theorem chain_eval (D C : Wires.Code F) (mem : Mem F) (n : ℕ) :
    evaluate (chain D C n) mem = evaluate (n,C.2) (evaluate D mem) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,scan,eval_put,← chain,ih]
    rfl

@[simp] theorem eval_joined (D C : Wires.Code F) (mem : Mem F) :
    evaluate (joined D C) mem = evaluate C (evaluate D mem) :=
  chain_eval ..

theorem chain_size (D C : Wires.Code F) (n : ℕ) :
    (chain D C n).1 = D.1+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg Nat.succ ih

@[simp] theorem joined_size (D C : Wires.Code F) :
    (joined D C).1 = D.1+C.1 := chain_size ..

theorem Guard.join (d : Guard a b C) (g : Guard b c C') (p : a ≤ b) (q : b ≤ c) :
    Guard a c (joined C C') := by
  suffices ∀ n ≤ C'.1, Guard a c (chain C C' n) from this _ le_rfl
  intro n h
  induction n with
  | zero => exact d.extend q
  | succ n ih =>
    rw [chain,scan,← chain]
    intro i m
    change i < (chain C C' n).1 + 1 at m
    change a ≤ (store _ _ (C'.2 n) i).1 ∧ (store _ _ (C'.2 n) i).1 < c
    by_cases r : i = (chain C C' n).1
    · subst i
      rw [store_same]
      exact ⟨p.trans (g n h).1,(g n h).2⟩
    rw [store_other _ _ r]
    exact ih (by omega) i (by omega)

theorem paid_joined {ι : Type*} {Y : Type} {A : ι → Y} {t : ι → ℝ}
    {C D : ι → Wires.Code F} (d : Paid F A D t) (p : Paid F A C t)
    (h : Budget t) (b : ∀ i, ((C i).1:ℝ) ≤ t i) :
    Paid F A (fun i => joined (D i) (C i)) t := by
  let u := fun z : ((Wires.Code F × Wires.Code F) × ℕ) × Wires.Code F =>
    put z.2 (z.1.1.2.2 z.1.2)
  exact (d.pair p).seq <| payScan (n:=fun z => z.2.1) (s:=Prod.fst)
    (by circuit) (by circuit) (show Fixed F u by unfold u; circuit) h b

end NR15.Root.Loom
