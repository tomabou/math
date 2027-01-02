import NR15.Root.GalleryPivot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Gallery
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

open Display
abbrev Envelope (F : Type) := Receipt F × Phase.Pair F × ℕ × ℕ
abbrev Edition (F : Type) := Turn.Receipt F × Carrier.Notes F × Gate.Board × Cards F × Mem Bool
def confirmed (x : Receipt F) := rollback x.2.1 x.2.2
def issue (x : Envelope F) (t : Turn.Ticket F) :=
  Turn.ticket x.2.2.1 x.2.2.2 x.1.1.1 x.2.1 t
def dispatch (x : Receipt F) (z : Turn.Receipt F) : Dispatch F :=
  ((x.1.1,Gate.Horizon.current (Cargo.panel x.1.2) x.2.2,Cargo.book x.1.2),
    (z.1.2.2.1.1,z.2.1),confirmed x)
abbrev Sent (F : Type) := Envelope F × Turn.Receipt F
def job (F : Type) [Field F] [DecidableEq F] (δ : 0 < ε) :
    Job F (Envelope F) (Edition F) :=
  ((Job.fast _ _ quick_assign).along Prod.fst (by circuit)).seq <|
    ((Turn.job F δ).along (fun y => issue y.1 y.2) (by circuit)).seq <|
    (Job.step (fun z => (z.1.1,z.2)) (by circuit)).seq <|
    ((Turn.flush F).along (fun y : Sent F => (y.1.1.1.1,y.2,Cargo.notes (confirmed y.1.1)))
      (by circuit)).seq <|
    ((Job.fast _ _ quick_activate).along (fun y => dispatch y.1.1.1 y.1.2) (by circuit)).seq <|
    Job.step (fun y => (y.1.1.2,y.1.2,y.2)) (by circuit)

def factor (N L : ℕ) := 129+2*Carrier.markup L (TF.scale N)

theorem paid {x : Envelope F} {z : Turn.Receipt F} {e : Carrier.Notes F}
    (n : ℕ)
    (a : (assign x.1).2.1+1 ≤ n)
    (b : (Turn.job F δ).Runs (issue x (assign x.1)) z n)
    (c : (Turn.flush F).Runs (x.1.1.1,z,Cargo.notes (confirmed x.1)) e n)
    (d : price (dispatch x.1 z)+1 ≤ n) :
    (job F δ).Runs x (z,e,activate (dispatch x.1 z)) n :=
  ⟨(x,assign x.1),⟨rfl,rfl,a⟩,((x,assign x.1),z),⟨rfl,b⟩,(x,z),
    ⟨rfl,(Turn.job F δ).pos b⟩,((x,z),e),⟨rfl,c⟩,(((x,z),e),activate (dispatch x.1 z)),
    ⟨rfl,rfl,d⟩,rfl,(Turn.job F δ).pos b⟩

end NR15.Root.Board.Gallery
