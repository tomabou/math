import NR15.Root.Shape
import NR53.Magnitude

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}

variable (store₀ : Stored K owner e χ v₁) (token : ∀ i, f₁ (e i) = f i)
  (rd : Reading pre a b w.wire w.pegs w.vec e χ)
  (s : Framed w) (s₁ : Stars K owner) (p₀ : Painted w K f χ price b)

variable {z₀ : Strip} {y : Vista} (st : StripAt w z₀) (vs : VistaAt w K f y)
    (g₀ : Gauged w K f Δ)

variable {lo hi : ℕ}

local notation "base₀" => (Rack.sheet w K f)
local notation "all₀" => Loom.atlas (Rack.sheet w K f) (Rack.D w K f)
local notation "ink₀" => painted z₀ (Loom.atlas (Rack.sheet w K f) (Rack.D w K f))

variable (foot : Foot w)
local notation "N" => Fintype.card I
local notation "BW" => Finset.card (Spine.dark χ univ)
local notation "PW" => darkQuota χ G
local notation "R₀" => (Finset.card (Spine.dark χ univ)+1)
local notation "D₀" => (darkQuota χ G+1)
local notation "art" => picture z₀ lo hi (Finset.card (Spine.dark χ univ)+1) (darkQuota χ G+1)
local notation "cut₀" => min (lo+1) (len z₀)

variable {g₁ : Stack} {o : Mem ℕ} {order : Mem (ℕ × ℕ)} {M : Mem Stack}
  (pg : Programmed (I:=I) (F:=F) K owner f ρ G e o (w.R K f) (w.V K f) (w.X K f) (w.D K f) w.vec w.label
    (w.sheet K f) p (J₁++J₂) W χ)
  (timeline : Index.Presents order 0 (J₁++J₂))
  (mark₀ : ∀ k ∈ G, lo ≤ w.first (chair order o e k) ∧ w.first (chair order o e k) < hi ∧
    w.width ≤ chair order o e k)

variable (shape : Shape w G lo hi J₁ J₂)

abbrev Album (F : Type) := ((Strip × ℕ × ℕ) × (Seed F × Mem F × Leads F)) ×
  (ℕ × Stack × Mem ℕ) × (Mem (ℕ × ℕ) × ℕ × ℕ) × Mem Stack

def album (z : Strip) (lo hi : ℕ) (v : Seed F) (f : Mem F) (P : Leads F) (b : ℕ)
    (g : Stack) (o : Mem ℕ) (order : Mem (ℕ × ℕ)) (p q : ℕ) (M : Mem Stack) :
    Album F := (((z,lo,hi),v,f,P),(b,g,o),(order,p,q),M)

def band (v : Seed F) (l : Stack) := picked l (shade v)
abbrev Chart := Stack × Stack × ℕ

def chart (x : Album F) : Chart := (band x.1.2.1 (source x.1.2.1),
  band x.1.2.1 x.2.1.2.1,logFactor ((source x.1.2.1).1+1))

def window (x : Album F × Chart) : Window :=
  (x.1.1.1.1,x.1.1.1.2,x.2.1.1 + 1,x.2.1.1-x.2.2.1.1+1)

def loadFile (x : (Album F × Chart) × Vista) : File F :=
  let a := x.1.1
  (((a.1.1.1,x.2),a.1.2),((x.1.2.2.2+4,8*((source a.1.2.1).1+1),a.2.1.1),a.2.1.2),a.2.2)

def chartCost (x : Album F) :=
  (source x.1.2.1).1 + x.2.1.2.1.1 + logFactor ((source x.1.2.1).1+1)

theorem quick_chart : Quick F (chartCost (F:=F)) chart := by
  have c := Quick.unit (chartCost (F:=F))
  let f := fun x : Album F × ℕ => shade x.1.1.2.1 x.2
  let u := fun x : Album F => source x.1.2.1
  let v := fun x : Album F => x.2.1.2.1
  have l : Fixed F f := by unfold f; circuit
  have p := Stack.paid_take (fun x => x) (show Fixed F u by unfold u; circuit) l c
    (fun i => by dsimp [u,chartCost]; push_cast; linarith [(show (0:ℝ) ≤ logFactor ((source i.1.2.1).1+1) by positivity),
      (show (0:ℝ) ≤ i.2.1.2.1.1 by positivity)])
  have q := Stack.paid_take (fun x => x) (show Fixed F v by unfold v; circuit) l c
    (fun i => by dsimp [v,chartCost]; push_cast; linarith [(show (0:ℝ) ≤ logFactor ((source i.1.2.1).1+1) by positivity),
      (show (0:ℝ) ≤ (source i.1.2.1).1 by positivity)])
  have j : Fixed F (fun x : Album F => (source x.1.2.1).1+1) := by circuit
  have t := (j.asInt.paid (fun x => x) c).seq (paid_log F (fun x => (source x.1.2.1).1+1) c
    fun i => le_trans (Nat.cast_le.mpr (show logFactor _ ≤ chartCost i from Nat.le_add_left ..))
      (le_add_of_nonneg_right zero_le_one))
  exact p.pair (q.pair t)

def play (F : Type) [Field F] [DecidableEq F] : Job F (Album F) (Package F) :=
  ((Job.fast chartCost chart quick_chart).along (fun x => x) (by circuit)).seq <|
    ((Job.fast fuel view quick_picture).along window (by circuit)).seq <|
      (Job.step loadFile (by circuit)).seq (run F)

end NR15.Root.Roll
