import NR15.Root.PrintWidth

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

def learn (z : DNS.Book) (s : DNS.Stack) (n : ℕ) :=
  scan z (fun i b => Index.put b (s.2 i)) n

def deliverAll (E : Mem DNS.Stack) (s : DNS.Stack) (n : ℕ) :=
  scan Book.zero (fun i b => learn b (E (s.2 i)) (E (s.2 i)).1) n

def lineOf (E : Mem DNS.Stack) (s : DNS.Stack) :=
  (deliverAll E s s.1).1

theorem learned (q : Book.Good W₁ S) (s : DNS.Stack) (n : ℕ) :
    Book.Good (learn W₁ s n) (S ∪ support (s.front n)) := by
  induction n with
  | zero => simpa [learn,scan,Stack.front,support] using q
  | succ n ih =>
    rw [Stack.front_succ,union_insert]
    exact Index.put_ok ih _

theorem received (E : Mem DNS.Stack) (s : DNS.Stack) (n : ℕ) :
    Book.Good (deliverAll E s n)
      ((support (s.front n)).biUnion fun i => support (E i)) := by
  induction n with
  | zero => simpa [deliverAll,scan,Stack.front,support] using Book.empty
  | succ n ih =>
    rw [Stack.front_succ,biUnion_insert,union_comm]
    exact learned ih (E (s.2 n)) _

def Folders (e : I → ℕ) (h : I → I) (η : ℕ → Finset I) (E : Mem DNS.Stack) :=
  ∀ i, DNS.Stack.Lists (E i) ((Wires.touched h (η i)).image e)

theorem Folders.lists (b : Folders e₀ owner η E₁)
    (p : Stack.Lists ids R) :
    Stack.Lists (lineOf E₁ ids) ((Wires.touched owner (Net.support η R)).image e₀) := by
  convert (received E₁ ids ids.1).lists using 1
  · rfl
  rw [show ids.front ids.1 = ids from rfl,p.1]
  simp_rw [(b _).1]
  ext j
  simp [Net.support,Wires.touched]
  grind

theorem Folders.cost (b : Folders e₀ owner η E₁)
    (p : Stack.Lists ids R) :
    ∑ i ∈ range ids.1, ((E₁ (ids.2 i)).1 + 1) ≤ volume η R := by
  rw [p.sum (fun j => (E₁ j).1 + 1)]
  exact sum_le_sum fun i _ => by
    rw [(b i).2,Nat.add_comm]
    exact Nat.add_le_add_left (card_image_le.trans (card_filter_le ..)) _

end NR15.Root.Loom
