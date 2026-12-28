import GMP.Tour.Cells
import GMP.Tour.Cuts

/-!
# The number of chord classes after tile lookups

Weakly increasing replacement of ranks by interval numbers cannot
create a strict crossing. The count is linear in the directory size
even when an interval contains many different chords.
-/

namespace GMP.Tour

def classify (p : Table) (bits : ℕ) (c : Chord) : Chord :=
  ((tileAt p bits c.1).1,(tileAt p bits c.2).1)

variable {V L marker bits : ℕ} {rank home mate rot f : ℕ → ℕ} {p : Table}

theorem Translates.chords (h : Translates L f p) (small : p.size ≤ 2^bits)
    {s : Finset Chord} (nest : Nested s) (fit : ∀ c ∈ s, c.1 ≤ c.2 ∧ c.2 < L) :
    (s.image (classify p bits)).card ≤ 3*p.size := by
  have strict (x y : ℕ) (hx : x < L)
      (lt : (tileAt p bits x).1 < (tileAt p bits y).1) : x < y := by
    exact lt_of_not_ge fun ge => lt.not_ge (h.monotone small ge hx)
  have no : Nested (s.image (classify p bits)) := by
    intro a ha b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hb
    rintro ⟨x,y,z⟩
    obtain ⟨lc,uc⟩ := fit c hc
    obtain ⟨ld,ud⟩ := fit d hd
    exact nest c hc d hd ⟨strict _ _ (lc.trans_lt uc) x,strict _ _ (ld.trans_lt ud) y,
      strict _ _ uc z⟩
  apply no.card
  intro x hx
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨lc,uc⟩ := fit _ hc
  exact ⟨h.monotone small lc uc,(h.cell small uc).1.1⟩

theorem Wiring.class_count (w : Wiring V L home mate) (r : Rotation V L home rot)
    (o : Ordered L marker (rot ∘ mate) rank) (s : Finset ℕ)
    (within : ∀ i ∈ s, i < L) (h : Translates L f p) (small : p.size ≤ 2^bits) :
    ((s.image (ends rank mate)).image (classify p bits)).card ≤ 3*p.size := by
  apply h.chords small (w.nested r o s within)
  intro c hc
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
  have lt := within x hx
  have a := o.bound lt
  have b := o.bound (w.bound _ lt)
  unfold ends
  dsimp only
  omega

end GMP.Tour
