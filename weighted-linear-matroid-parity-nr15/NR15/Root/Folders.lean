import NR15.Root.Mailbox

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

def labels (B : Pack F) (E : Mem DNS.Stack) (n : ℕ) : Mem DNS.Stack :=
  scan (fun _ => Stack.zero)
    (fun i a => store a i (lineOf E (sheet B i).2)) n

theorem labels_get (B : Pack F) (E : Mem DNS.Stack) (m : i < n) :
    labels B E n i = lineOf E (sheet B i).2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [labels,scan]
    by_cases e : i = n
    · subst i; exact store_same ..
    exact (store_other _ _ e).trans (ih (by omega))

def Quoted (B : Pack F) (L : Log F) :=
  ∀ i (m : i < L.length), DNS.Stack.Lists (sheet B i).2 L[i].2

theorem Quoted.reached (a : Quoted B L) (t : size B = L.length)
    (h : Folders e₀ owner η E₁)
    (x w : Sheet F) (v : ℕ → I → F) (g : Stack) (M : Mem (Wires.Principal F)) :
    Wires.Reach e₀ owner (Sheet.sequence x w v η L)
      (medals B g M (labels B E₁ (size B))) := by
  constructor
  intro j m
  simp only [Sheet.sequence,List.length_map] at m
  simp only [Sheet.sequence,List.getElem_map,Wires.arms,medals,labels_get B E₁ (t.symm ▸ m : j < size B)]
  exact h.lists (a j m)

def Sizes (B : Pack F) (E : Mem DNS.Stack) (n : ℕ) :=
  ∀ i < size B,
    (∑ j ∈ range (sheet B i).2.1, ((collect (E,(sheet B i).2) j).1+1)) ≤ n

theorem Quoted.sizes (a : Quoted B L) (t : size B = L.length)
    (h : Folders e₀ owner η E₁) (c : ∀ e ∈ L, volume η e.2 ≤ n) :
    Sizes B E₁ n := by
  intro i m
  rw [t] at m
  exact (h.cost (a i m)).trans (c _ (List.getElem_mem m))

end NR15.Root.Loom
