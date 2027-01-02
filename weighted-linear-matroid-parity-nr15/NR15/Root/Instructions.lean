import NR15.Root.ForkAction

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable  {book : Book} {c : ℕ} 


variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

variable {A : Columns F} {links : Mem ℕ} {mark : DNS.Book} {P Q : Finset ℕ}

open Flag.Symbol.Sheet
variable {x x₀ x₁ x₂ : Sheet F} {L M₀ H₀ : Log F} {t : Tag F} {e : Hint F}

variable {r₀ r₁ r₂ : Stock F}

variable {z : Twins F} {pred : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {voice : Voice F} {u₀ u₁ u₂ : Plot F}

abbrev Core (F : Type) := Stock F × Vault × Plot F
abbrev Op := Bool × (ℕ × ℕ) × DNS.Book
abbrev Stack := ℕ × Mem Op
abbrev State (F : Type) := Core F × Stack

def startCmd (i j : ℕ) (m : DNS.Book) : Op := (false,(i,j),m)
def endCmd (i j : ℕ) : Op := (true,(i,j),DNS.Book.zero)
def blank : Op := endCmd 0 0
def zero : Stack := (0,fun _ => blank)
def push (s : Stack) (t : Op) : Stack := (s.1+1,store s.2 s.1 t)
def pop (s : Stack) : Stack := (s.1-1,store s.2 (s.1-1) blank)
def front (s : Stack) := s.2 (s.1-1)
def ValidStack (s : Stack) := ∀ i, s.1 ≤ i → s.2 i = blank

variable {stack : Stack} {cmd : Op}

theorem zero_stack : ValidStack zero := fun _ _ => rfl

theorem ValidStack.push (e : ValidStack stack) (cmd : Op) :
    ValidStack (push stack cmd) := by
  intro i l
  change stack.1+1 ≤ i at l
  simp [Index.push,store,show i ≠ stack.1 by omega,e _ (by omega : stack.1 ≤ i)]

theorem pop_push (e : ValidStack stack) (cmd : Op) : pop (push stack cmd) = stack := by
  refine Prod.ext rfl ?_
  funext i
  by_cases f : i = stack.1
  · subst i; simp [pop,push,e _ le_rfl]
  simp [pop,push,store,f]

@[simp] theorem front_push (stack : Stack) (cmd : Op) :
    front (push stack cmd) = cmd := by simp [front,push]

def ask (c : Core F) (i : ℕ) := leader (height c.1) c.2.1.1.1 i

def lower (c : Core F) (i j : ℕ) :=
  if ask c i < ask c j then (j,i) else (i,j)

def asked (c : Core F) (t : Op) : Start F :=
  let v := lower c t.2.1.1 t.2.1.2
  ((c.1,c.2.1,ask c v.1,ask c v.2),v,t.2.2,c.2.2)

def absorbAt (r : Stock F) (f : Vault) (u : Plot F) (i j : ℕ) : Core F :=
  (lose r i,fuse (height r) f i j,u)

def openNode (x : State F) := (asked x.1 (front x.2),pop x.2)
def closeNode (x : State F) : State F :=
  let a := (front x.2).2.1
  (absorbAt x.1.1 x.1.2.1 x.1.2.2 a.1 (ask x.1 a.2),pop x.2)
def highStep (x : State F) := height x.1.1

set_option maxHeartbeats 1500000 in
theorem quick_open : Quick F highStep (openNode (F:=F)) := by
  unfold openNode asked lower ask leader root; quick
set_option maxHeartbeats 1500000 in
theorem quick_close : Quick F highStep (closeNode (F:=F)) := by
  unfold closeNode absorbAt ask leader fuse combine root; quick

end NR15.Root.Index
