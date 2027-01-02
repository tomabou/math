import NR15.Tier.SliceSite
/-! Local arithmetic gives the same result on exactly the fields
required by the terminal reduction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level
open NR15.Tier.Wire.Reader (run Computed Source Shelved)
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F} {n : ℕ}
  {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n} {f : Axis x ↪ Fin n}
  {C Y : Matrix (Fin n) (Fin n) F} {u W : Fin n → Fin n → F}


namespace Site
variable (a : Site x X ρ j f)
include a

theorem compressed (s : Source X ρ C u) (b : Computed X ρ C u Y W)
    (y : Shelved X ρ C) : Site (reduced x) X ρ j f := by
  refine ⟨⟨a.view.file,a.view.map,?_,?_⟩,a.root,a.home,a.original,a.address,a.side,
    a.paired,a.fees⟩
  · obtain ⟨E,V,_,_,_,T,D,g,M,c,_⟩ := y
    obtain ⟨e,t⟩ := c.listed
    have q := a.covered s c
    have z : Wire.Partial.lists a.index (slots x).2 := fun _ => rfl
    intro i k
    change Axis x at i k
    change Wire.Reader.exposed (Deal.map x)
      (Wire.Partial.read (ticket x (Wire.Reader.prepare (file x)).2)).1 (f i).val (f k).val =
      Wire.Reader.exposed (run X).2.1 (run X).2.2.1 (f i).val (f k).val
    rw [a.view.map,a.view.file,Wire.Reader.exposed,Wire.Reader.exposed]
    by_cases l : (run X).2.1 (f k).val = 0
    · rw [ite_eq_left l,ite_eq_left l]
    rw [ite_eq_right l,ite_eq_right l]
    obtain ⟨w,m⟩ := a.locate b c k l
    rw [m]
    have h := q.copy z a.axis_ids (rows x) (count X) w (number x i)
    have p := (Wire.Partial.restored z a.axis_ids _ w (number x i)).trans h
    have g' : physicalAxis x f (number x i) = f i := by simp [physicalAxis]
    erw [g',Wire.Reader.boxed c t] at p
    exact p
  obtain ⟨E,V,_,_,_,T,D,g,M,c,_⟩ := y
  obtain ⟨e,t⟩ := c.listed
  have q := a.covered s c
  have z : Wire.Partial.lists a.index (slots x).2 := fun _ => rfl
  intro i k l
  change (Wire.Partial.read (ticket x (Wire.Reader.prepare (file x)).2)).2 _ _ = _
  rw [a.view.file]
  have g' (j) : physicalAxis x f (number x j) = f j := by simp [physicalAxis]
  have v : (physicalAxis x f (number x i)).val < count X := by erw [g'];exact l
  have r := (a.axis_row _).mpr v
  have h := q.pull z a.axis_ids _ (number x k) r v
  have d : rows x ≤ 2*pairs x := Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  have p := (Wire.Partial.restored_at a.axis_ids _ _ _ r d).trans h
  erw [g',g',Wire.Reader.boxed c t] at p
  exact p
end Site

def Cell.reduced (d : Cell F) : Cell F where
  x := Deal.reduced d.x
  n := d.n
  X := d.X
  ρ := d.ρ
  j := d.j
  f := d.f
  C := d.C
  Y := d.Y
  u := d.u
  W := d.W
  raw := d.raw
  site := d.site.compressed d.source d.values d.shelved
  source := d.source
  values := d.values
  shelved := d.shelved
  screen := ⟨d.screen.centre,d.screen.blank,d.screen.pure,d.screen.free,
    d.screen.span,d.screen.watch⟩

end NR15.Tier.Deal

