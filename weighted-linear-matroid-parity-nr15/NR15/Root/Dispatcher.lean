import NR15.Root.Instructions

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

variable {stack : Stack} {cmd : Op}

def redir (r : Stock F) (f : Vault) (u : Plot F)
    (i j k : ℕ) (a : DNS.Book) (s : Stack) : State F :=
  ((r,f,u),push (push s (startCmd i j a)) (startCmd k j (put a k)))

def borrow (r : Stock F) (f : Vault) (u : Plot F)
    (i j k : ℕ) (a : DNS.Book) (s : Stack)
    (y : Device F) (l : ℕ) (ρ : F) : State F :=
  ((add r (truncate y k) l (i,j,ρ),f,u),
    push (push (push s (endCmd i j)) (startCmd j (free r) a))
      (startCmd k (free r) (put a k)))

abbrev Task (F : Type) := Start F × Stack
abbrev Done (F : Type) := Task F × Built F
def endNode (x : Done F) : State F :=
  let r := x.1.1.1.1
  let f := x.2.2.1.1
  let u := x.2.2.1.2
  let i := x.1.1.1.2.2.1
  let j := x.1.1.1.2.2.2
  let d := x.2.1.1
  let k := splitAt d
  let a := x.2.1.2
  let s := x.1.2
  let ρ := subtractor d
  if quietMode d then
    (absorbAt r f (record u (i,j,ρ) x.2.2.2) i j,s)
  else if straight d then redir r f u i j k a s
  else borrow r f u i j k a s d.1.2 d.2 ρ

def finishStep (x : Done F) := height x.1.1.1.1
set_option maxHeartbeats 2400000 in
theorem quick_end : Quick F finishStep (endNode (F:=F)) := by
  unfold endNode absorbAt fuse combine root; quick

def closing (x : State F) := (front x.2).1
def busy (x : State F) := decide (0 < x.2.1)

def dispatch (F : Type) [Field F] [DecidableEq F] : Job F (State F) (State F) :=
  Job.toggle closing (by circuit) (Job.fast highStep closeNode quick_close)
    ((Job.fast highStep openNode quick_open).seq <|
      ((action F).along Prod.fst (by circuit)).seq (Job.fast finishStep endNode quick_end))

abbrev Travel (F : Type) [Field F] [DecidableEq F] := Job.Path (dispatch F) busy
def launch (c : Core F) (s : Stack) (i j : ℕ) (m : DNS.Book) : State F :=
  (c,push s (startCmd i j m))

theorem dispatch_open {r : Core F} {m : DNS.Book} {a : Start F} {v : Built F}
    (t : ValidStack stack) (l : asked r (startCmd i j m) = a) (e : height r.1 + 1 ≤ n)
    (u : (action F).Runs a v n) :
    Travel F (launch r stack i j m) (endNode ((a,stack),v)) n 1 := by
  subst a
  refine Job.Path.single (by simp [busy,launch,push]) (Job.branch_false ?_ ?_)
  · simp [closing,launch,startCmd]
  refine ⟨(asked r (startCmd i j m),stack),⟨?_,e⟩,(_,v),⟨rfl,u⟩,rfl,e⟩
  simp [openNode,launch,pop_push t]

end NR15.Root.Index
