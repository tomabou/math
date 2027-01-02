import NR15.Root.Medals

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

def Cold (g : DNS.Stack) (o : Mem ℕ) := ∀ i, i ∉ support g → o i = 0

theorem cold_apply {α : Type} (d : Cold g₁ o₀) (f : ℕ → α) :
    Stack.spread g₁ (fun _ => f 0) (fun i => f (o₀ i)) = fun i => f (o₀ i) := by
  funext i
  by_cases q : i ∈ support g₁
  · exact Stack.spread_on q
  rw [Stack.spread_off q,d i q]

theorem pay_cold {ι : Type*} {X α β : Type} {x : ι → X} {t : ι → ℝ}
    {g : ι → DNS.Stack} {o : ι → Mem ℕ} {u : ι → α} {f : α × ℕ → β}
    (a : Paid F x g t) (b : Paid F x o t) (c : Paid F x u t)
    (h : Fixed F f) (l : Budget t) (m : ∀ i, ((g i).1:ℝ) ≤ t i)
    (d : ∀ i, Cold (g i) (o i)) :
    Paid F x (fun i j => f (u i,o i j)) t := by
  let z := (DNS.Stack × Mem ℕ × α)
  let k := fun q : z × ℕ => f (q.1.2.2,q.1.2.1 q.2)
  let e := fun q : z => fun _ : ℕ => f (q.2.2,0)
  have w := Fixed.var (F:=F) (X:=z × ℕ)
  have w' := Fixed.var (F:=F) (X:=z)
  have h₁ : Fixed F k := (w.fst.snd.snd.pair (w.fst.snd.fst.get w.snd)).seq h
  have h₂ : Fixed F e := ((w'.snd.snd.pair (Fixed.num 0)).seq h).empty
  exact ((a.pair (b.pair c)).seq (Stack.pay_spread h₁ w'.fst h₂ l m)).congr
    (fun i => cold_apply (d i) (fun j => f (u i,j)))

end NR15.Root.Loom
