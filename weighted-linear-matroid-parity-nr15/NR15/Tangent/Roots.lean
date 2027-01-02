import NR15.Tangent.Course
import NR15.Tangent.Rooted
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tangent

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge NR53.Wedge.Spin.Crop
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Crag
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)
variable {F : Type} [Field F] [DecidableEq F] {n m a b k l t : ℕ}
  {e : Fin m ↪ Fin n} {i j z : Fin m}
  {p p' q q' : Pile F} {x y : Cabinet F} {r : Fin n → Fin n} {s : Fin m → Fin m}
  {A N : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin m) (Fin m) F}
  {D : Plate F n} {E : Plate F m} {L G : Set (Fin m)}

  {h : Fin n → Pile F} {h' : Fin m → Pile F} {f g : Replace.Packet F}
open NR15.Wade
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
variable {f' : Replace.Packet F} {c : Fin m → ℕ} {o : ℕ}

def Tied (e : Fin m ↪ Fin n) (f g : Replace.Packet F) (k : ℕ) :=
  ∀ i : Fin m, e i ∈ Old.area n f k → ∀ t ≤ k, e i ∈ Old.area n f t →
    ∃ l, Course e f g t l

theorem rooted (c₀ : Catalog n x f) (c₁ : Catalog m y g)
    (d : Course e f g k l) (z : Tied e f g k)
    (h : i ∈ Q l) (w : Spans e (bottom x (e i)) (bottom y i))
    (s₀ : above f (e i) f.1 k = a) (s₁ : above g i g.1 l = b) :
    Rooted e x y i a b := by
  have r := d.mem.mpr h
  have l₀ := (up r d.left).trans (c₀.height _)
  have l₁ := (up h d.right).trans (c₁.height _)
  have y₁ := d.count i h
  refine ⟨by omega,?_,w⟩
  intro t u
  obtain ⟨k',v,m,x₀⟩ := selected (i:=e i) (f:=f) (a:=t) (t:=k+1) (by rw [succ r];omega)
  obtain ⟨l',u'⟩ := z i r k' (Nat.le_of_lt_succ v) m
  have a₀ := u'.mem.mp m
  have g := u'.here a₀
  rw [c₀.value u'.left m,c₁.value u'.right a₀,← u'.count i a₀,x₀] at g
  exact g

structure Sources (x y : Cabinet F) (e : Fin m ↪ Fin n) (i : Fin m) : Prop where
  name : Spans e (bottom x (e i)) (bottom y i)
  fee : leafPrice n x (e i) = leafPrice m y i
  sum : Pile.Sums (e i).val (x.2 (e i).val) ∧ Pile.Sums i.val (y.2 i.val)
  truth : TrueDepth (x.2 (e i).val) ∧ TrueDepth (y.2 i.val)

theorem Sources.wages (h : Sources x y e i) (v : Rooted e x y i a b)
    (q₀ : Level.Own x n) (q₁ : Level.Own y m) (p₀ : a < depth x (e i).val)
    (p₁ : b < depth y i.val) :
    Slice.wage x (a+1) (e i).val = Slice.wage y (b+1) i.val := by
  rw [Slice.wage,Slice.wage,source_rate h.sum.1 q₀,source_rate h.sum.2 q₁,h.fee,
    buried_cash h.sum.1 p₀,buried_cash h.sum.2 p₁,v.buried_eq h.truth.1 h.truth.2]

end NR15.Tangent
