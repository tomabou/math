import GMP.Panels.GlyphRoots

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical

namespace Woods

variable (w : Woods c s p) (ins : Physical.Insertion c s t d b)
  (chart : Physical.Chart c M s p) {i j : V}


include w ins chart

theorem ranked :
    let q := Physical.patch d M p b
    ∃ (r : ℕ) (D : V → ℕ), (∀ {x i}, q x = Physical.unit i → D i = r) ∧
      ∀ {x i j}, q x = (some i,some j) → D i < D j := by
  intro q
  obtain ⟨r,D,rooted,lt⟩ := w.dated
  let now (i : V) := ∃ x, q x = Physical.unit i
  let E (i : V) := if now i then r+1 else D i
  have following (i : V) : D i ≤ E i := by
    unfold E
    split
    · next yes =>
      obtain ⟨x,hit⟩ := yes
      obtain ⟨_,eq⟩ := unit ins chart hit
      rw [rooted eq]
      omega
    exact le_rfl
  have atRoot {x i : V} (e : q x = Physical.unit i) : E i = r+1 :=
    ite_eq_left (show now i from ⟨x,e⟩)
  refine ⟨r+1,E,fun {_ _} => atRoot,?_⟩
  intro x i j hit
  have no : ¬now i := by
    rintro ⟨y,e⟩
    have used : (q x).1 = some i := by rw [hit]
    have old : (q y).1 = some i := by rw [e]; rfl
    obtain rfl : x = y := single w ins used old
    rw [hit] at e
    cases e
  have eq : E i = D i := ite_eq_right no
  rw [eq]
  rcases before ins chart x hit with old|⟨l,g⟩
  · exact (lt old).trans_le (following _)
  rw [rooted l,atRoot (x := d.bud) ((Physical.patch_bud (d := d) (M := M)
    (p := p) (b := b)).trans g)]
  omega

end Woods
end GMP.Panels.Charted
