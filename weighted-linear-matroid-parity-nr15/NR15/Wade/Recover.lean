import NR15.Wade.Respond
import NR15.Crag.Seal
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

def Together (e : Fin m ↪ Fin n) (x y : Cabinet F) (a b : ℕ) (L : Set (Fin m)) :=
  ∀ i ∈ L, Bridge e (past x a (e i)) (past y b i)

theorem together (c : Arbor x A a (e j) (e '' L) D v)
    (d : Arbor y B b j L E v') (t : Together e x y a b L) : Duo e D E L := by
  obtain ⟨_,p₀,q₀⟩ := c.piles
  obtain ⟨_,p₁,q₁⟩ := d.piles
  exact duo p₀ p₁ (fun i z => (t i z).shift (q₀ _ ⟨i,z,rfl⟩) (q₁ i z))

theorem recover (c : Arbor x A a (e j) (e '' L) D v)
    (d : Arbor y B b j L E v') (t : Duo e D E L)
    (hi : i ∈ L) :
    ∃ u, Within (E.cell (E.pin i)) u ∧ Within (D.cell (D.pin (e i))) (incl F e u) ∧
    colsMap v' u = axis F i ∧ colsMap v (incl F e u) = axis F (e i) := by
  obtain ⟨_,_,_,_,d₀,l,_,_⟩ := c.cells
  obtain ⟨_,_,_,_,d₁,r,s,h⟩ := d.cells
  have b := d₁.child i hi
  obtain ⟨q,v₀⟩ := t.region d₀.subset d₁.subset b
  obtain ⟨u,u₀,k⟩ := Twig.keyed r d₁ s h hi
  have y := l.trees _ q
  rw [v₀] at y
  have g := responds (r.trees _ b) y (fun i m => t.next _ (d₁.subset _ b m))
  refine ⟨u,u₀,?_,k,?_⟩
  · rw [t.pin i hi,v₀]
    exact carries u₀ e
  rw [carry u₀ g,k,incl_axis]

theorem same (c : Sealed x A N a (e j) (e '' L) D v)
    (d : Arbor y B b j L E v') (t : Duo e D E L) (hi : i ∈ L) (hz : z ∈ L)
    (g : ∀ i ∈ L, ∀ j ∈ L, N (e i) (e j) = B i j)
    (w : D.price (e i) + D.price (e z) ≤ 0) : D.K (e i) (e z) = E.K i z := by
  obtain ⟨_,_,_,_,d₀,l,_,_⟩ := c.cells
  obtain ⟨_,_,_,_,d₁,r,_,_⟩ := d.cells
  have h₁ : e i ∈ e '' L := ⟨i,hi,rfl⟩
  have h₂ : e z ∈ e '' L := ⟨z,hz,rfl⟩
  have m : D.pin (e i) = D.pin (e z) ↔ E.pin i = E.pin z := by
    rw [t.pin _ hi,t.pin _ hz,e.injective.eq_iff]
  by_cases b : E.pin i = E.pin z
  · rw [d₀.distinct _ h₁ _ h₂ (m.mpr b),d₁.distinct _ hi _ hz b]
  obtain ⟨u,x₀,x₁,y₀,y₁⟩ := recover c.toArbor d t hi
  obtain ⟨v,z₀,z₁,q₀,q₁⟩ := recover c.toArbor d t hz
  rw [← Twig.recover_entry l d₀ h₁ h₂ (mt m.mp b) x₁ z₁ y₁ q₁,
    ← Twig.recover_entry r d₁ hi hz b x₀ z₀ y₀ q₀,
    c.equal _ h₁ _ h₂ w _ _ (x₁.widen (d₀.subset _ (d₀.child _ h₁)))
      (z₁.widen (d₀.subset _ (d₀.child _ h₂))) y₁ q₁]
  exact across (x₀.widen (d₁.subset _ (d₁.child _ hi)))
    (z₀.widen (d₁.subset _ (d₁.child _ hz))) g

end NR15.Wade
