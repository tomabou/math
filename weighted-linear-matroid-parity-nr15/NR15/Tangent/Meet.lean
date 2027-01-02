import NR15.Tangent.Roots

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

theorem join (c₀ : Catalog n x f) (c₁ : Catalog m y g)
    (t₀ : Level.Sound n x) (t₁ : Level.Sound m y)
    (d : Course e f g k l) (z : Tied e f g k)
    (v : ∀ i ∈ Q l, Sources x y e i)
    (s₀ : (f.2.1.2 k).1 = (e j).val) (s₁ : e j ∈ P k)
    (s₂ : above f (e j) f.1 k = a) :
    Match e x y a (above g j g.1 l) j := by
  let b := above g j g.1 l
  have p := d.mem.mp s₁
  have s : (g.2.1.2 l).1 = j.val := d.pin.fixed.mp s₀
  have h₁ : Q l = Level.cell y b j := c₁.group t₁.own t₁.order d.right p s
  have p₀ (i) (r : i ∈ Q l) := (Logbook.rank c₀.marked d.left (d.mem.mpr r) s₁).trans s₂
  have p₁ (i) (r : i ∈ Q l) : above g i g.1 l = b := Logbook.rank c₁.marked d.right r p
  have t (i) (r : i ∈ Q l) := rooted c₀ c₁ d z r (v _ r).name (p₀ i r) (p₁ i r)
  have v₀ (i) (r : i ∈ Q l) := (p₀ i r).symm.trans_lt (c₀.bound d.left (d.mem.mpr r))
  have v₁ (i) (r : i ∈ Q l) := (p₁ i r).symm.trans_lt (c₁.bound d.right r)
  refine ⟨v₀ j p,h₁ ▸ p,?_,?_,?_,?_⟩
  · rw [← s₂,← h₁,← c₀.group t₀.own t₀.order d.left s₁ s₀,d.zone]
  · rw [← h₁];exact v₁
  · rw [← h₁];exact fun _ r => (t _ r).link
  rw [← h₁]
  exact fun _ r => (v _ r).wages (t _ r) t₀.own t₁.own (v₀ _ r) (v₁ _ r)

end NR15.Tangent
