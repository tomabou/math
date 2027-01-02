import NR15.Root.OpenUnit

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

variable {c₀ c₁ c₂ : Core F} {b₀' b₁ b₂ : ℕ}

variable {a₁ a₂ m m₁ m₂ d₀ d₁ d₂ b₃ : ℕ} {book₀ book₁ : DNS.Book} {u₃ : Plot F}

variable {mask : Mem Bool} {v₀ : ℕ}

open NR15.Root.Flag
variable {J J₁ J₂ : Net.Plan}

variable {a₀' a₁' a₂' : Archive F} {history : Mem Receipt} {order : Mem (ℕ × ℕ)}

variable {τ : Schema}

variable {s : Intervals}

open DNS.RangeCheck
variable {ids : DNS.Stack} {bp : Mem (Blank F)}

abbrev Workshop (F : Type) := (ℕ × DNS.Stack) × Mem (Blank F)
abbrev Installed (F : Type) := Mem (Device F) × Mem ℕ
abbrev Shop (F : Type) := Vault × Installed F
abbrev Item (F : Type) := (Workshop F × ℕ) × Shop F

def recNo (z : Item F) := z.1.1.1.2.2 z.1.2
def fetchOne (z : Item F) : Launch F :=
  ((z.1.1.1.1,z.1.1.2 (recNo z)),z.2.1)
def putUnit (r : Installed F) (i : ℕ) (p : Device F × ℕ) : Installed F :=
  (store r.1 i p.1,store r.2 i p.2)
def packedOne (w : Item F × Here F) : Shop F :=
  (w.2.1,putUnit w.1.2.2 (recNo w.1) w.2.2)

def unpackUnit (F : Type) [Field F] [DecidableEq F] : Job.Body F (Workshop F) (Shop F) :=
  ((light F).along fetchOne (by circuit)).seq (Job.step packedOne (by circuit))

def initialTable (F : Type) [Field F] : Installed F :=
  (fun _ => device false 0 0 0 (fun _ => 0),fun _ => 0)

def Current (X D : Finset ℕ) (σ : Schema) (x : Sheet F) (α : World)
    (S : Finset ℕ) (s : Installed F) :=
  ∀ i ∈ S, Image X D α σ (x.cols i) (s.1 i) ∧
    Parent X (x.cols i) (s.2 i) ∧ ink (s.1 i) = x.ink i

theorem Current.add {r : Installed F} (a : Current X D σ x α S r)
    (e : Includes α β) (z : Image X D β σ (x.cols i) y)
    (u : Parent X (x.cols i) j) (t : ink y = x.ink i) :
    Current X D σ x β (insert i S) (putUnit r i (y,j)) := by
  intro k m
  by_cases l : k = i
  · subst k;simpa [putUnit] using And.intro z (And.intro u t)
  obtain ⟨v,w,d⟩ := a _ ((mem_insert.mp m).resolve_left l)
  simpa [putUnit,store_other _ _ l] using And.intro (v.expand e) (And.intro w d)

def feeTable (h : ℕ) (ids : DNS.Stack) (bp : Mem (Blank F)) (n : ℕ) :=
  ∑ i ∈ range n, lightFee h (bp (ids.2 i))

def PreUnits (X D : Finset ℕ) (σ : Schema) (x : Sheet F)
    (ids : DNS.Stack) (bp : Mem (Blank F)) :=
  DNS.Stack.Lists ids x.lead ∧ ∀ i ∈ x.lead, Staged X D σ (x.cols i) (bp i) ∧
    ink (bp i).2 = x.ink i

theorem PreUnits.expand (a : PreUnits X D σ x ids bp) (l : Layout X D h α σ)
    (b : Room N X D x.live x.link h α f c)
    (s : X ⊆ N) (g : Good X x) (m : n ≤ ids.1) :
    ∃ β r k d, Includes α β ∧
      Job.Trace (unpackUnit F) ((h,ids),bp) (f,initialTable F) n r k ∧
      Room N X D x.live x.link h β r.1 d ∧
      Current X D σ x β (DNS.RangeCheck.support (ids.front n)) r.2 ∧
      k + charge h d ≤ 1 + charge h c + feeTable h ids bp n := by
  induction n with
  | zero =>
    refine ⟨_,_,_,_,.refl _,.nil,b,?_,by simp [feeTable]⟩
    simp [Current,DNS.Stack.front,DNS.RangeCheck.support]
  | succ n ih =>
    obtain ⟨β,r,k,d,e,t,v,u,y⟩ := ih (by omega)
    obtain ⟨q,j⟩ := a.2 _ (a.1.get m)
    obtain ⟨γ,z,p,w,e',tf,r',f',d',a',b'⟩ := open_one (l.expand e) v s g q
    have jt : (unpackUnit F).Runs ((((h,ids),bp),n),r)
        (z.1,putUnit r.2 (ids.2 n) z.2) w :=
      ⟨(_,z),⟨rfl,tf⟩,rfl,Job.pos _ tf⟩
    refine ⟨_,_,_,_,e.trans e',t.push jt,r',?_,?_⟩
    · rw [DNS.Stack.front_succ]; exact u.add e' f' d' (a'.trans j)
    rw [show feeTable h ids bp (n+1) = feeTable h ids bp n + lightFee h (bp (ids.2 n)) by
      simp only [feeTable,sum_range_succ]]
    omega

end NR15.Root.Index
