import FastLDMI.Blocking.Selector

/-! Remove the private pairs of a valid stage selection. -/

namespace FastLDMI.Blocking.Selector
open LDMI Finset Layers

variable {U V K : Type} [Field K] [DecidableEq U] {q : Selector U}
    {R : Records U K} {rows : U → Word V K} {i j x y : U} {P S T : Finset U}

theorem Selected.mem (c : q.Selected P) (py : y ∈ P) (ey : y ∈ q.Y) :
    q.head y ∈ P := (mem_inter.mp (Relabel.mem c (mem_inter.mpr ⟨py,ey⟩))).1

theorem Selected.inj (c : q.Selected P) (pi : i ∈ P) (ei : i ∈ q.Y)
    (pj : j ∈ P) (ej : j ∈ q.Y) (e : q.head i = q.head j) : i = j :=
  Relabel.inj c (mem_inter.mpr ⟨pi,ei⟩) (mem_inter.mpr ⟨pj,ej⟩) e

theorem Selected.onto (c : q.Selected P) (px : x ∈ P) (ex : x ∈ q.X) :
    ∃ y ∈ P, y ∈ q.Y ∧ q.head y = x := by
  obtain ⟨y,hy,g⟩ := Relabel.onto c x (mem_inter.mpr ⟨px,ex⟩)
  exact ⟨y,(mem_inter.mp hy).1,(mem_inter.mp hy).2,g⟩

def partner (q : Selector U) (m : U → U) (v : U) := m (q.head (m v))

theorem Map.partner_eq (r : q.Map R rows) (e : y ∈ q.Y) :
    q.partner R.m (R.m y) = R.m (q.head y) := by rw [partner,r.invol (right e)]

theorem Map.paired (r : q.Map R rows) (c : q.Selected P) :
    Relabel ((P ∩ q.Y).image R.m) ((P ∩ q.X).image R.m) (q.partner R.m) where
  mem v hv := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    rw [r.partner_eq (mem_inter.mp hy).2]
    exact mem_image_of_mem _ (Relabel.mem c hy)
  inj v w hv hw e := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    rw [r.partner_eq (mem_inter.mp hi).2,r.partner_eq (mem_inter.mp hj).2] at e
    exact congrArg _ (Relabel.inj c hi hj (r.inj
      (left (r.inX (mem_inter.mp hi).2)) (left (r.inX (mem_inter.mp hj).2)) e))
  onto v hv := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := Relabel.onto c _ hx
    exact ⟨_,mem_image_of_mem _ hy,r.partner_eq (mem_inter.mp hy).2⟩

theorem Map.partners (r : q.Map R rows) (c : q.Selected P) :
    (P ∩ q.base).image R.m =
    (P ∩ q.Y).image R.m ∪ ((P ∩ q.Y).image R.m).image (q.partner R.m) := by
  have e : ((P ∩ q.Y).image R.m).image (q.partner R.m) = (P ∩ q.X).image R.m := by
    ext i
    exact ⟨fun hi => by obtain ⟨j,hj,rfl⟩ := mem_image.mp hi; exact (r.paired c).mem hj,
      fun hi => mem_image.mpr ((r.paired c).onto _ hi)⟩
  rw [e,base,inter_union_distrib_left,image_union,union_comm]

variable [DecidableEq V]

theorem Map.pendant (r : q.Map R rows) (c : q.Selected P) (b : q.Private R.m P S) :
    Pendant R.A (values rows) S ((P ∩ q.Y).image R.m) (q.partner R.m) where
  left _ hi := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨p,e⟩ := mem_inter.mp hy
    exact (b _ (right e)).mpr p
  right _ hi := by
    obtain ⟨x,hx,e⟩ := mem_image.mp ((r.paired c).mem hi)
    obtain ⟨p,z⟩ := mem_inter.mp hx
    rw [← e]
    exact (b _ (left z)).mpr p
  out _ hi h := by
    obtain ⟨x,hx,e⟩ := mem_image.mp ((r.paired c).mem hi)
    obtain ⟨y,hy,g⟩ := mem_image.mp h
    have ne := r.inj (left (mem_inter.mp hx).2) (right (mem_inter.mp hy).2) (e.trans g.symm)
    exact disjoint_left.mp r.disjoint (mem_inter.mp hx).2 (ne ▸ (mem_inter.mp hy).2)
  one _ _ hi hj := (r.paired c).inj hi hj
  edge _ hi := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact (r.exit (mem_inter.mp hy).2 _).mpr (r.partner_eq (mem_inter.mp hy).2)
  silent _ hi := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact r.silent (right (mem_inter.mp hy).2)
  leaf _ hi j _ e := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    rw [r.partner_eq (mem_inter.mp hy).2]
    exact (r.exit (mem_inter.mp hy).2 _).mp e

variable [Fintype U] [Fintype V] {z : Option (V → K)}

theorem Map.shorten (r : q.Map R rows) (p : Paired R.m P) (sub : P ⊆ R.E)
    (d : Disjoint T R.E) (c : q.Selected P) :
    Observes R.A (values rows) (T ∪ P) z ↔
      Observes R.A (values rows) (T ∪ (P ∩ q.base)) z := by
  have h := (r.pendant c (r.screen p d)).erase (z := z) R.alt
  rw [← r.partners c] at h
  have e : (T ∪ P) \ ((P ∩ q.base).image R.m) = T ∪ (P ∩ q.base) := by
    have l := r.split p sub
    have a : Disjoint T ((P ∩ q.base).image R.m) := d.mono_right
      (fun _ hi => sub (l ▸ mem_union_right _ hi))
    have b : Disjoint q.base ((P ∩ q.base).image R.m) := by
      rw [disjoint_right]
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact r.privateSlot (mem_inter.mp hj).2
    ext i
    rw [disjoint_left] at a b
    have w := Finset.ext_iff.mp l i
    grind
  rw [e] at h
  exact h

end FastLDMI.Blocking.Selector
