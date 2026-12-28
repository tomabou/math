import GMP.Panels.TipGuard

/-!
# Transforming present physical labels to original units

Every inserted tip saves one original unit. For each position, sum
that unit over incident tips and add the original unit at a real
position. This identity holds even for a retired position, whose
code represents zero.
-/

namespace GMP.Panels

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}

def atom (x a : V) : Bit := if x = a then 1 else 0

def glyph (u : Physical.Code V) (a : V) : Bit :=
  (if u.1 = some a then 1 else 0) + (if u.2 = some a then 1 else 0)

@[simp] theorem glyph_unit (x a : V) : glyph (Physical.unit x) a = atom x a := by
  simp [glyph, Physical.unit, atom]

@[simp] theorem glyph_nil (a : V) : glyph Physical.nil a = 0 := by
  simp [glyph, Physical.nil]

theorem glyph_both (x y a : V) :
    glyph (Physical.both (Physical.unit x) (Physical.unit y)) a = atom x a + atom y a := by
  simp [glyph, Physical.both, Physical.unit, atom]

structure Charted (c : Config V) (s : State V Bit) (p : V → Physical.Code V)
    (f : V × V → V) : Prop where
  original : ∀ e ∈ s.dummy, c.real (f e) = true
  coordinates : ∀ x, s.known x = true ∨ c.real x = true → ∀ a,
    glyph (p x) a = (if c.real x then atom x a else 0) +
       ∑ e ∈ s.dummy, Physical.bit s.A e.1 x * atom (f e) a

namespace Charted

theorem identity [Fintype V] (c : Config V) (M : V → V → Bit) :
    Charted c (c.start M) Physical.unit Prod.fst := by
  constructor
  · simp [Config.start]
  · intro x live a
    have r : c.real x = true := by simpa [Config.start] using live
    simp [r, Config.start]

theorem stable (old : Charted c s p f) (same : t.A = s.A) (eq : t.dummy = s.dummy)
    (added : ∀ x, t.known x = true → s.known x = true ∨ c.real x = true) :
    Charted c t p f := by
  constructor
  · rw [eq]; exact old.original
  · rw [same,eq]
    intro x h a
    exact old.coordinates x (h.elim (added x) Or.inr) a

theorem patch_old (ins : Physical.Insertion c s t d b)
    (chart : Physical.Chart c M s p) (g : p d.g = Physical.unit y)
    (prior : d.old x) (a : V) :
    glyph (Physical.patch d M p b x) a =
      glyph (p x) a + Physical.bit t.A d.tip x * atom y a := by
  by_cases hit : Adj t.A d.tip x
  · rw [Pf.bit_one hit]
    rw [ins.matrix] at hit
    obtain ⟨inside,arc⟩ := (ins.ok.tip prior).mp hit
    rcases ins.two x prior inside arc.symm with rfl | rfl
    · rw [Physical.patch_g ins.ok, g, glyph_unit, glyph_nil, one_mul]
      exact (show ∀ a : Bit, 0 = a + a by decide) _
    · by_cases same : x = d.g
      · rw [same,Physical.patch_g ins.ok, g, glyph_unit, glyph_nil, one_mul]
        exact (show ∀ a : Bit, 0 = a + a by decide) _
      have shift := (Physical.shift_iff ins.ok chart.sound ins.whole).mpr ⟨same,inside,arc.symm⟩
      obtain ⟨z,hz⟩ := chart.pending x (ins.heads _ inside arc.symm).1
      simp [Physical.patch, prior.1, prior.2, same, shift, hz, g, glyph_both]
  · rw [Physical.zero hit, zero_mul, add_zero]
    rw [ins.matrix] at hit
    by_cases inside : d.inside x = true
    · rw [Physical.unchanged ins.ok chart.sound ins.whole prior
          (fun arc => hit ((ins.ok.tip prior).mpr ⟨inside,arc.symm⟩))]
    · rw [Physical.patch_out ins.ok (Bool.eq_false_iff.mpr inside)]

end Charted

end GMP.Panels
