import NR15.Root.Crop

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

theorem tabQuick {P Q : Type} {t : P → ℕ} {a : P → Q} {f : P × ℕ → Q}
    (u : Fixed F t) (v : Fixed F a) (e : Fixed F f) :
    Quick F t (fun x => tab (a x) (t x) (fun i => f (x,i))) := by
  apply Paid.tabulate (Quick.unit t) (U:=fun _ => 1) (fun _ => le_rfl) 1
    (by intro i; simp) (Quick.fixed _ u) (Quick.fixed _ v)
  exact e.paid _ (fun _ => le_rfl)

def smallUnits (r : Stock F) (τ : Schema) :=
  tab (device false 0 0 (0:F) (fun _ => 0)) (free r)
    (fun j => truncate (units r j) (width τ))

def cropStock (r : Stock F) (τ : Schema) : Stock F :=
  ((height r,top r,τ),r.2.1,smallUnits r τ,linksOf r,tagsOf r)

def cropArchive (x : Archive F × Schema) : Archive F :=
  ((cropStock x.1.1.1 x.2,x.1.1.2),x.1.2)

def cropBill (x : Archive F × Schema) := free x.1.1.1

theorem quick_crop : Quick F cropBill (cropArchive (F:=F)) := by
  let f := fun p : (Archive F × Schema) × ℕ =>
    truncate (units p.1.1.1.1 p.2) (width p.1.2)
  have r := tabQuick (show Fixed F (cropBill (F:=F)) by circuit)
    (show Fixed F (fun _ : Archive F × Schema => device false 0 0 (0:F) (fun _ => 0)) by circuit)
    (show Fixed F f by unfold f; circuit)
  let g := fun p : (Archive F × Schema) × Mem (Device F) =>
    let r := p.1.1.1.1
    ((((height r,top r,p.1.2),r.2.1,p.2,linksOf r,tagsOf r),p.1.1.1.2),p.1.1.2)
  exact (Paid.input.pair r).thenFixed (show Fixed F g by unfold g; circuit) (Quick.unit _)

def refocus (F : Type) [Field F] [DecidableEq F] :=
  Job.fast (F:=F) cropBill (cropArchive (F:=F)) quick_crop

theorem crop_unit (s : Stocked X D σ h α x r₀) (g : Good X x)
    (m : i ∈ x.named) (τ : Schema) :
    units (cropStock r₀ τ) i = truncate (units r₀ i) (width τ) :=
  by simp only [cropStock,units,smallUnits,tab_in _ _ (show i < free r₀ from by rw [s.free];exact g.1.early _ m)]

end NR15.Root.Index
