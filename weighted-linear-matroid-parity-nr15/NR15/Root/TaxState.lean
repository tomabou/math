import NR15.Root.TaxVolume

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Tax
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}


open Fare
variable {g Q₀ Y₀ H₁ W₀ W₁ : ℕ} {U₁ : Finset I} {c₁ : ∀ i, Y i}

variable {s₁ : Phase.Pair F} {thin₁ sum₁ bill₁ : ℕ}
    {p₃ q₃ p₄ q₄ L₀ : ℕ} {u₄ u₅ u₆ : Place (Axis I Y) F}
    {J₁ : Job F (TF.Request F) (Loom.Package F)}
open Gallery

def bank (N Q R g G H : ℕ) (ε : ℝ) (W : ℕ) :=
  Fare.level N Q G H ε (Fare.exponent Q R g G W)
def wage (Q R g G H : ℕ) (ε : ℝ) (W : ℕ) :=
  Fare.allot Q H ε (Fare.exponent Q R g G W)
def rate (Q R g W : ℕ) (D : Port.Factors F) := Band.Fits Q (power Q R g W) D

structure Room (N Q R L : ℕ) (h : Axis I Y → Axis I Y) (χ : Axis I Y → Bool)
    (u : Place (Axis I Y) F) : Prop where
  space : Cargo.mass u.c + 4*Decay.left h u.S u.V u.e ≤ N
  dark : Cargo.load u.c + 3*Decay.right h χ u.S u.V u.e ≤ Q
  white : u.p + Decay.left h u.S u.V u.e ≤ N*L
  black : u.q + Decay.right h χ u.S u.V u.e ≤ R*L

structure Stage (M : Matrix (Plain I Y) (Plain I Y) F) (W U V : Finset I)
    (o a c : ∀ i,Y i) (rank : ∀ i,Y i → ℕ) (γ : Plain I Y → Bool) (id : Plain I Y → ℕ)
    (v : View F) (N Q R g G H L : ℕ) (ε : ℝ) (S : Finset J) (s : Phase.Pair F)
    (h : Axis I Y → Axis I Y) (z u : Place (Axis I Y) F) (cache : Cache F)
    (p q thin spent bill width : ℕ) : Prop where
  progress : Phase.Progress M W U V o a c rank γ id v N R g ε S s thin spent bill
  volume : Volume R g o a s width
  seed : Admissible rank o a (W \ U) id γ v s.1.1 s.1.2
  scope : Scope (remaining M o a U) rank o a h (W \ U) u.S
  base : Gallery.Current M W U o a rank γ id v s h N z
  clean : Haul.blank z
  now : Gallery.Current M W U o a rank γ id v s h N u
  clear : u.d = Marks.blank u.c
  flow : Cargo.Flow (capacity v) z.c u.c p q
  room : Room N Q R L h (color γ) u
  running : Running (Band.kit N Q G H) (bank N Q R g G H ε width)
    (Cargo.panel z.c) (consume v s z.c) cache

def value (s : Phase.Pair F) (z u : Place (Axis I Y) F) (cache : Cache F) (p q : ℕ) :
    Gallery.Output F := (s,(z.c,cache),u.c,p,q)

end NR15.Root.Board.Tax
