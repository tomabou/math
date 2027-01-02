import NR15.Root.ClipData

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

abbrev Pitch (F : Type) := Tune F × Vault × Tone F
abbrev ToneData (F : Type) := (Tone F × Device F) × ℕ

def blend (a : Pitch F) : Form F :=
  (chart a.1.1,a.2.1,hiDev a.1,loDev a.1,a.2.2.2.2)
def tip (a : Pitch F × Vault × Device F) : Ask F :=
  let σ := chart a.1.1.1
  ((height a.1.1.1,false,width σ,width σ),σ,a.2.1,truncate a.2.2 a.1.2.2.1)

def prepare (F : Type) [Field F] [DecidableEq F] : Job F (Tune F) (Vault × ToneData F) :=
  ((tone F).along id (by circuit)).seq <|
    ((operate F).along blend (by circuit)).seq <|
      ((query F).along tip (by circuit)).seq <|
        Job.step (fun x => (x.2.1,(x.1.1.2.2,x.1.2.2),x.2.2)) (by circuit)

def ratio (X : Finset ℕ) (x : Sheet F) (i j k : ℕ) := hi X x i j k / lo x j k

structure Judgment (X D : Finset ℕ) (σ : Schema) (h : ℕ) (α : World)
    (x : Sheet F) (r : Stock F) (i j : ℕ) (P Q : Finset ℕ)
    (k : ℕ) (y : Device F) (l : ℕ) : Prop where
  start : Fit X D σ h α x r i j P Q
  peak : PairPeak X (hi X x i j) (lo x j) k
  blend : Blended X D α σ (units r (x.link i)) (units r (x.link j)) (ratio X x i j k) y
  parent : Parent X (get σ (truncate y k)) l


variable (p₀ : Fit X D σ h α x r₀ i j P Q)
include p₀

theorem Fit.prepare (r : Room N X D x.live x.link h α f c) (e : X ⊆ N) :
    ∃ β k y l g n d, Includes α β ∧
      (Index.prepare F).Runs (request r₀ f x i j) (g,(scored X x i j k,y),l) n ∧
      Room N X D x.live x.link h β g d ∧ Judgment X D σ h β x r₀ i j P Q k y l ∧
      n + charge h d ≤ 3*rate h σ +
        full h σ * points (x.ink (x.link i)) (ratio X x i j k) + charge h c := by
  obtain ⟨k,g,m,d,u,s,q,a⟩ := p₀.pitch r e
  let ρ := ratio X x i j k
  obtain ⟨β,z,y,v,b,w₁,w₂,w₃,w₄,w₅⟩ := subtraction (ρ:=ρ) s p₀.frame p₀.image₁ (p₀.colored q)
  have p := p₀.expand w₁
  obtain ⟨g',l,n,d',r',q',t',a'⟩ := w₃.parent e p₀.appeal.good p.frame
    ((self_image w₄.ready (w₄.cut_lt p.image₁.cut)).truncated k)
  rw [p₀.stock.color _ p₀.appeal.late] at w₅
  let x₀ := request r₀ f x i j
  let x₁ : Pitch F := (x₀,g,scored X x i j k)
  have h₁ : blend x₁ = (σ,g,units r₀ (x.link i),units r₀ (x.link j),ρ) := by
    simp [x₁,x₀,request,blend,scored,ratio,ρ,p₀.stock.chart,hiDev,loDev]
  have h₂ : tip (x₁,z,y) = ((h,false,width σ,width σ),σ,z,truncate y k) := by
    simp [tip,x₁,x₀,request,scored,p₀.stock.chart,p₀.stock.height]
  refine ⟨β,k,y,l,g',m+v+n,d',w₁,
    ⟨x₁,⟨rfl,(tone F).mono u (by omega)⟩,(x₁,z,y),⟨rfl,?_⟩,((x₁,z,y),g',l),
      ⟨rfl,?_⟩,⟨rfl,by have := (query F).pos r'; omega⟩⟩,q',⟨p,q,w₄,t'⟩,?_⟩
  · rw [h₁]; exact (operate F).mono w₂ (by omega)
  · rw [h₂]; exact (query F).mono r' (by omega)
  change _ ≤ _ + full h σ * points (x.ink (x.link i)) ρ + _
  omega

end NR15.Root.Index
