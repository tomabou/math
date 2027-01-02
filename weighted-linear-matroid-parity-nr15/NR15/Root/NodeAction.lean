import NR15.Root.Perform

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

abbrev Built (F : Type) := (ToneData F × DNS.Book) × Played F
abbrev Start (F : Type) := Tune F × (ℕ × ℕ) × DNS.Book × Plot F

def startAt (a : Start F) := introSlot a.1.1 a.2.2.1 a.2.1.1 a.1.2.2.1 a.2.1.2 a.1.2.2.2
def beginAt (a : (Start F × DNS.Book) × Vault × ToneData F) : Desk F :=
  let z := a.1.1.1
  (((z.1,a.2.1,z.2.2),a.2.2),a.1.2,a.1.1.2.2.2)

def action (F : Type) [Field F] [DecidableEq F] : Job F (Start F) (Built F) :=
  ((replay F).along startAt (by circuit)).seq <|
    ((prepare F).along (fun x => x.1.1) (by circuit)).seq <|
      ((perform F).along beginAt (by circuit)).seq <|
        Job.step (fun x => ((x.1.2.2,x.1.1.2),x.2)) (by circuit)

def startAction (r : Stock F) (f : Vault) (x : Sheet F) (i j : ℕ) (m : DNS.Book)
    (p : Plot F) : Start F :=
  (request r f x i j,(i,j),m,p)

structure Before (a : Start F) (g : Vault) (y : ToneData F) (m : DNS.Book) (n : ℕ) : Prop where
  prior : (replay F).Runs (startAt a) m n
  work : (prepare F).Runs a.1 (g,y) n

theorem Before.finish {a : Start F} {g : Vault} {y : ToneData F}
    {res : Played F} (p : Before a g y mark n)
    (w : (perform F).Runs (beginAt ((a,mark),g,y)) res k) :
    (action F).Runs a ((y,mark),res) (n+k) :=
  ⟨(a,mark),⟨rfl,(replay F).mono p.prior (by omega)⟩,((a,mark),g,y),
    ⟨rfl,(prepare F).mono p.work (by omega)⟩,(_,res),⟨rfl,(perform F).mono w (by omega)⟩,
    ⟨rfl,by have := (perform F).pos w; omega⟩⟩

variable (p₀ : Fit X D σ h α x r₀ i j P Q)
include p₀

theorem Fit.begin (r : Room N X D x.live x.link h α f c) (e : X ⊆ N)
    (m : DNS.Book.Good mark S) (u₀ : Plot F) :
    ∃ β k y l g n d a, Includes α β ∧
      Before (startAction r₀ f x i j mark u₀) g (proto X x i j k y l) a n ∧
      Room N X D x.live x.link h β g d ∧ Judgment X D σ h β x r₀ i j P Q k y l ∧
      DNS.Book.Good a (Q ∪ P ∪ S) ∧
      n + charge h d ≤ 4*rate h σ +
        full h σ * points (x.ink (x.link i)) (ratio X x i j k) + charge h c := by
  obtain ⟨a,u,b⟩ := p₀.replay m
  obtain ⟨β,k,y,l,g,n,d,w,v,o,j₁,t⟩ := p₀.prepare r e
  exact ⟨_,_,_,_,_,rate h σ+n,_,_,w,⟨(Index.replay F).mono u (by omega),
    (Index.prepare F).mono v (by omega)⟩,o,j₁,b,by omega⟩

end NR15.Root.Index
