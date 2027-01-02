import NR15.Root.JumpOrder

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

abbrev Masking := Mem Bool × DNS.Book
def bar (e : Wires.Principal F) (i : ℕ) (v : Masking) : Masking :=
  if e.1 then (v.1,DNS.Book.push v.2 i) else (store v.1 e.2.1 false,v.2)
def lock (g : DNS.Stack) (M : Mem (Wires.Principal F)) :=
  scan (all,DNS.Book.zero) (fun i => bar (M (g.2 i)) (g.2 i))
def remaining (g : DNS.Stack) (M : Mem (Wires.Principal F)) := (lock g M g.1).1
def hidden (M : Mem (Wires.Principal F)) (D : Finset ℕ) :=
  (D.filter fun i => !(M i).1).image fun i => (M i).2.1
def extra (M : Mem (Wires.Principal F)) (D : Finset ℕ) := D.filter fun i => (M i).1

theorem lock_fields (z : Stack.Lists g₁ S) (M : Mem (Wires.Principal F)) (b : n ≤ g₁.1) :
    let q := lock g₁ M n
    (∀ i, q.1 i = true ↔ i ∉ hidden M (support (g₁.front n))) ∧
    DNS.Book.Good q.2 (extra M (support (g₁.front n))) := by
  induction n with
  | zero =>
    simpa [lock,all,Stack.front,support,scan,hidden,extra] using DNS.Book.empty
  | succ n ih =>
    obtain ⟨a,d⟩ := ih (by omega)
    have t : g₁.2 n ∉ extra M (support (g₁.front n)) := fun y =>
      z.fresh b (mem_filter.mp y).1
    rw [Stack.front_succ]
    change (∀ i, (bar _ _ (lock g₁ M n)).1 i = true ↔ _) ∧
      DNS.Book.Good (bar _ _ (lock g₁ M n)).2 _
    cases h : (M (g₁.2 n)).1 with
    | false =>
      refine ⟨fun i => ?_,by simpa [bar,extra,h,filter_insert] using d⟩
      by_cases u : i = (M (g₁.2 n)).2.1
      · simp [u,bar,h,hidden,filter_insert]
      simpa [bar,h,hidden,filter_insert,u,store_other _ _ u] using a i
    | true =>
      refine ⟨fun i => ?_,by simpa [bar,extra,h,filter_insert] using d.push t⟩
      simpa [bar,h,hidden,filter_insert] using a i

def listOpen (keep : Mem Bool) :=
  scan DNS.Book.zero (fun i s => if keep i then DNS.Book.push s i else s)

theorem listOpen_good (keep : Mem Bool) (n : ℕ) :
    DNS.Book.Good (listOpen keep n) ((range n).filter fun i => keep i) := by
  induction n with
  | zero => simpa [listOpen,scan] using DNS.Book.empty
  | succ n ih =>
    rw [range_add_one,filter_insert]
    change DNS.Book.Good (if keep n then DNS.Book.push (listOpen keep n) n else listOpen keep n) _
    split
    · exact ih.push (by simp)
    exact ih

end NR15.Root.Loom
