import NR15.Root.Engage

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

variable {units₀ : Installed F} {pos : Mem ℕ}

abbrev Crate (F : Type) :=
  (Profile × ℕ × Mem ℕ) × Intervals × DNS.Stack × Mem (Blank F)

def shipment (h : ℕ) (σ : Schema) (l n : ℕ) (pos : Mem ℕ)
    (s : Intervals) (ids : DNS.Stack) (bp : Mem (Blank F)) : Crate F :=
  (((h,l,σ),n,pos),s,ids,bp)

def firstBatch (x : Crate F) :=
  (((x.1.1.2.2,x.2.1),count x.1.1.2.2),hall x.1.2.2)
def secondBatch (x : Crate F × Vault) :=
  ((((x.1.1.1.1,x.1.2.2.1),x.1.2.2.2),x.1.2.2.1.1),x.2,initialTable F)
def finalBatch (x : (Crate F × Vault) × Shop F) : Bench F :=
  (x.1.1.1,x.1.1.2.2.1,x.2.2)

def originArchive (s : Stock F) (b : Vault) : Archive F :=
  ((s,b,0,fun _ => ((0,0,0),DNS.Stack.zero)),fun _ => (((0,0),(0,0)),0,false))

def unpack (F : Type) [Field F] [DecidableEq F] : Job F (Crate F) (Archive F) :=
  ((addStripe F).cycle.along firstBatch (by circuit)).seq <|
    ((unpackUnit F).cycle.along secondBatch (by circuit)).seq <|
    ((engage F).along finalBatch (by circuit)).seq <|
      Job.step (fun x => originArchive x.2 x.1.2.1) (by circuit)

def shelf (h : ℕ) (σ : Schema) (l n : ℕ) (p : Mem ℕ) (ids : DNS.Stack)
    (z : Shop F) : Archive F :=
  originArchive (bench (rack h σ l n p ids z.2)) z.1

theorem unpack_run {z : Shop F}
    (t : (addStripe F).cycle.Runs (((σ,s),count σ),hall pos) f i)
    (e : (unpackUnit F).cycle.Runs ((((h,ids),bp),ids.1),f,initialTable F) z j) :
    (unpack F).Runs (shipment h σ l n pos s ids bp) (shelf h σ l n pos ids z)
      (i+j+n+ids.1+1) :=
  ⟨(shipment h σ l n pos s ids bp,f),⟨rfl,Job.mono _ t (by omega)⟩,
    ((shipment h σ l n pos s ids bp,f),z),⟨rfl,Job.mono _ e (by omega)⟩,
    (((shipment h σ l n pos s ids bp,f),z),bench (rack h σ l n pos ids z.2)),
    ⟨rfl,rfl,by change n+ids.1+1 ≤ _;omega⟩,rfl,Nat.succ_pos _⟩

end NR15.Root.Index
