import NR15.Wade.Terms

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Wade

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
  {u v : Fin n → Fin n → F} {u' v' : Fin m → Fin m → F}
  {h : Fin n → Pile F} {h' : Fin m → Pile F} {f g : Replace.Packet F}

variable (c : Match e x y a b j)
local notation "C" => Level.cell y b j
local notation "O" => e '' (Level.cell y b j)

theorem minimum (d : Sealed x A N a (e j) (e '' L) D v) (m : i ∈ L)
    (w : label x (e i).val a = (e j).val)
    (l : Slice.trial x a (e i).val ≠ 0) : D.price (e j) ≤ D.price (e i) := by
  by_cases h : i = j
  · subst i;exact le_rfl
  have h₀ : e i ∈ e '' L := ⟨i,m,rfl⟩
  simp only [Slice.trial,w,Fin.val_inj,e.injective.eq_iff,h,↓reduceIte,zero_add,
    scalar d.toArbor h₀] at l
  obtain ⟨_,_,_,_,h,_,_⟩ := d.cells
  exact (h.price _ h₀ l).1

include c in
theorem Match.project (x₀ : Sealed x A N a (e j) O D v)
    (y₀ : Arbor y B b j C E v')
    (g : ∀ i ∈ C, ∀ j ∈ C, N (e i) (e j) = B i j)
    (u : i ∈ C) (t : z ∈ C)
    (cost : lowerFee x (e j,a) (e i) + lowerFee x (e j,a) (e z) = 0) :
    projected x (e j,a) (e i) (e z) = projected y (j,b) i z := by
  have hw (i) (m : i ∈ C) : e i ∈ O := ⟨i,m,rfl⟩
  have q := together x₀.toArbor y₀ c.merge
  have h (i) (m : i ∈ C) (z) (n : z ∈ C)
      (w : D.price (e i) + D.price (e z) ≤ 0) :
      Slice.inside x a (e i).val (e z).val = Slice.inside y b i.val z.val := by
    rw [x₀.entry _ (hw _ m) _ (hw _ n),y₀.entry _ m _ n,same x₀ y₀ q m n g w]
  change Slice.wage x (a+1) _ + Slice.wage x (a+1) _ = 0 at cost
  rw [x₀.price _ (hw _ u),x₀.price _ (hw _ t)] at cost
  dsimp only [projected]
  rw [h i u z t cost.le,← c.trial u,← c.trial t]
  have l : Slice.trial x a (e i).val * Slice.inside x a (e j).val (e z).val =
      Slice.trial x a (e i).val * Slice.inside y b j.val z.val := by
    by_cases r : Slice.trial x a (e i).val = 0
    · rw [r,zero_mul,zero_mul]
    have := minimum x₀ u (c.old u).2 r
    rw [h j c.owner z t (by omega)]
  rw [l]
  by_cases r : Slice.trial x a (e z).val = 0
  · rw [r,zero_mul,zero_mul]
  have := minimum x₀ t (c.old t).2 r
  rw [h i u j c.owner (by omega)]

end NR15.Wade
