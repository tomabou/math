import NR15.Root.PrintTape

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

abbrev Voice (F : Type) := (Bool × Device F × Device F × F) × DNS.Book × DNS.Book
abbrev Alarm (F : Type) := Tracker F × Voice F
abbrev Watch (F : Type) := Alarm F × (Vault × Plot F) × Bool

def select (a : Alarm F) (i : ℕ) : DNS.Book :=
  let v := a.2.1
  let σ := a.1.1.2.1
  let J := if v.1 then get σ v.2.2.1 i else deltaVal v.2.1 v.2.2.1 v.2.2.2 σ i
  put (if a.1.1.2.2.1 || decide (J = 0) then a.2.2.1 else a.2.2.2) i

def pulse (a : Alarm F) (f : Vault) (b : Plot F) (i : ℕ) : Watch F :=
  if i = 0 then (a,(f,b),false)
  else (a,(kill f i,record b (direct F i) (select a i)),true)
def tick (F : Type) [Field F] [DecidableEq F] : Job F (Watch F) (Watch F) :=
  ((probe F).along (fun s => (s.1.1,s.2.1.1)) (by circuit)).seq <|
    Job.step (fun z => pulse z.1.1 z.2.1 z.1.2.1.2 z.2.2) (by circuit)
def alarm (F : Type) [Field F] [DecidableEq F] :=
  ((tick F).loop (fun s => s.2.2) (by circuit)).seq <|
    Job.step (fun s => s.2.1) (by circuit)

def Alert (a : Alarm F) (Z : Finset ℕ) (pred : ℕ → Prop) (out : ℕ → Finset ℕ)
    (S : Finset ℕ) := ∀ i ∈ Z, pred i → DNS.Book.Good (select a i) (out i ∪ S)

variable {voice : Voice F} {u₀ u₁ u₂ : Plot F}

def ring (h : ℕ) (σ : Schema) (δ : Bool) (k : ℕ) (z : Twins F)
    (voice : Voice F) : Alarm F := (((h,σ,δ,k),z),voice)

def Ticks (a : Alarm F) (x y : Vault × Plot F) (n m : ℕ) :=
  Job.Path (tick F) (fun s => s.2.2) (a,x,true) (a,y,false) n m

theorem Latest.none (p : Latest Z pred i) (w : ∀ i ∈ Z, ¬pred i) : i = 0 :=
  by_contra fun e => w _ (p.chosen e).1 (p.chosen e).2

theorem Latest.first (p : Latest Z pred j) (m : i ∈ Z) (t : pred i)
    (w : ∀ j ∈ Z, i < j → ¬pred j) : j = i := by
  rcases lt_trichotomy j i with r|r|r
  · exact False.elim (p.missing _ m r t)
  · exact r
  have a := p.chosen (Nat.ne_of_gt (Nat.zero_lt_of_lt r))
  exact False.elim (w _ a.1 r a.2)

variable {a₃ : Alarm F}

theorem tick_run {g : Vault} (m : (Index.probe F).Runs (a₃.1,f) (g,i) n) (u₀ : Plot F) :
    (tick F).Runs (a₃,(f,u₀),true) (pulse a₃ g u₀ i) n :=
  ⟨(_,g,i),⟨rfl,m⟩,⟨rfl,(Index.probe F).pos m⟩⟩

end NR15.Root.Index
