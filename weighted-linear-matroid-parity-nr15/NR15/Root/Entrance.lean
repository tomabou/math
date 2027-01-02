import NR15.Root.Tendered

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.TF
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

open DNS DNS.Spine
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]

/-- Source, probe, ranking, price grading, first scratch address,
and optional distinguished star. -/
abbrev Request (F : Type) :=
  ((Seed F × Mem F) × Mem ℕ × Mem ℤ) × ℕ × Bool × ℕ

def request (v : Seed F) (d : Mem F) (r : Mem ℕ) (p : Mem ℤ) (a : ℕ)
    (special : Bool) (i : ℕ) : Request F :=
  (((v,d),r,p),a,special,i)

def special (h : I → I) (f : I → F) (e : I → ℕ) (G : Finset I) (v : Bool) (k : ℕ) :=
  if v then ∃ j, e j = k ∧ j ∉ G ∧ UnitStar h j (insert j G) ∧ (insert j G = univ → f j ≠ 0)
  else G = ∅

structure Valid (K : Matrix I I F) (h : I → I) (f : I → F) (ρ : I → ℕ)
    (G : Finset I) (e : I → ℕ) (χ : I → Bool) (price : I → ℤ) (x : Request F) :
    Prop where
  stored : Stored K h e χ x.1.1.1
  stars : Stars K h
  probe : ∀ i, x.1.1.2 (e i) = f i
  rank : ∀ i, x.1.2.1 (e i) = ρ i
  amount : ∀ i, x.1.2.2 (e i) = price i
  less : ∀ i, e i < x.2.1
  heavy : special h f e G x.2.2.1 x.2.2.2
  grade : Graded K χ Bool.not
  priced : Graded K price Neg.neg
  shade : ∃ u, Hubs.MonoRow χ u f
  charge : ∃ u, Hubs.MonoRow price u f
  ranked : Ranked h ρ
  fill : Saturated K h f
  pin : ∃ q, End univ f q

def scale (n : ℕ) := 2^30 * (logFactor (n+1))^6

def mass (G : Finset I) (χ : I → Bool) :=
  (Fintype.card I+1)*(darkQuota χ G+1) + (quota G+1)*((dark χ univ).card+1)

def fee (G : Finset I) (χ : I → Bool) (n : ℕ) := mass G χ * scale n

structure Reply (K : Matrix I I F) (h : I → I) (f : I → F) (ρ : I → ℕ)
    (G : Finset I) (e : I → ℕ) (χ : I → Bool) (price : I → ℤ) (a : ℕ)
    (w : Sequence I F) (q : I → I → F) (s : Package F) (Z : ℕ) : Prop where
  accepted : Accepted K h f ρ G χ w
  valid : Wires.Honors K h f ρ G e χ price a w s.1 q s.2
  total : (Wires.complete s.1.1).1.1 ≤ (Fintype.card I+1) * Z
  restricted : (Wires.restricted s.1.1).1.1 ≤ (dark χ univ).card * Z
  short : (Wires.plain s.1).1.1 ≤ (quota G+1) * Z
  block : (Wires.dense s.1).1.1 ≤ (darkQuota χ G+1) * Z
  extra : (outsideException G e s.1).card ≤ 4 * (quota G+1)
  dark : (Spine.dark χ (outsideException G e s.1)).card ≤ 2 * (darkQuota χ G+1)

def Sound (F : Type) [Field F] [DecidableEq F] (j : Job F (Request F) (Package F)) :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {K : Matrix I I F} {h : I → I} {f : I → F}
    {ρ : I → ℕ} {G : Finset I} {e : I → ℕ} {χ : I → Bool} {price : I → ℤ}
    {x : Request F}, Valid K h f ρ G e χ price x → ∀ {n : ℕ}, Fintype.card I ≤ n →
    ∃ s w q, j.Runs x s (fee G χ n) ∧ Reply K h f ρ G e χ price x.2.1 w q s (scale n)

end NR15.Root.TF
