import GMP.Trail.Walk

/-!
# Recovering a unit by summing labels

The calculation takes place over the two-element field. No
coordinates on a path occur twice. This also identifies the
indicator of a path via uniqueness of the inverse substitution.
-/

namespace GMP.Trail

open GMP.Search GMP.Panels UMP.HI

variable {V : Type} {c : Config V} {p : V → Physical.Code V}
  {i j x y a b : V} {l u v : List (V × V)}

variable [DecidableEq V]

namespace Walk

def indicator (l : List (V × V)) (x : V) : Bit :=
  if x ∈ l.map Prod.snd then 1 else 0

theorem telescope (w : Walk p i l) (a : V) :
    ((l.map Prod.snd).map fun x => glyph (p x) a).sum = atom i a := by
  induction w with
  | last e => simp [e,glyph,atom]
  | @step i j x e l t ih =>
    simp only [List.map_cons,List.sum_cons,ih,e]
    change glyph (Physical.both (Physical.unit i) (Physical.unit j)) a + atom j a = _
    rw [glyph_both,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem active (w : Walk p i l) (h : Charted.Forest c p)
    (m : x ∈ l.map Prod.snd) : glyph (p x) ≠ 0 := by
  obtain ⟨d,inc⟩ := h.rank
  obtain ⟨⟨z,y⟩,m,eq⟩ := List.mem_map.mp m
  change y = x at eq
  subst y
  have first := w.item m
  have ne : (p x).2 ≠ some z := fun e => (inc (Prod.ext first e)).false
  intro zero
  have := congrFun zero z
  simp [glyph,first,ne] at this

variable [Fintype V]

theorem weighted (w : Walk p i l) (h : Charted.Forest c p) (f : V → Bit) :
    ∑ x, indicator l x * f x = ((l.map Prod.snd).map f).sum := by
  have eq : Finset.univ.filter (fun x => x ∈ l.map Prod.snd) = (l.map Prod.snd).toFinset := by
    ext; simp
  rw [← List.sum_toFinset _ (w.simple h).2,← eq,Finset.sum_filter]
  simp [indicator,ite_mul]

theorem recover (w : Walk p i l) (h : Charted.Forest c p) (a : V) :
    ∑ x, indicator l x * glyph (p x) a = atom i a :=
  (w.weighted h _).trans (w.telescope a)

omit [DecidableEq V] in
theorem linear (w : Walk p i l) (h : Charted.Forest c p) :
    l.length ≤ Fintype.card V := by
  have := List.Nodup.length_le_card (w.simple h).1
  simpa using this

end Walk
end GMP.Trail
