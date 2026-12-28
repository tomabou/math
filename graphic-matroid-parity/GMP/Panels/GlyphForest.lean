import GMP.Panels.GlyphLineage

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical


/-- The current first coordinate identifies an edge or the root
unit of a replacement tree. A zero row carries no name. -/
structure Forest (c : Config V) (p : V → Physical.Code V) : Prop where
  unique : ∀ {x y i}, (p x).1 = some i → (p y).1 = some i → x = y
  complete : ∀ i, c.real i = true → ∃ x, (p x).1 = some i
  paired : ∀ {x j}, (p x).2 = some j → c.real j = true ∧ (p x).1 ≠ none
  rank : ∃ d : V → ℕ, ∀ {x i j}, p x = (some i,some j) → d i < d j

/-- Strengthen the rank condition by giving all roots the current date. -/
structure Woods (c : Config V) (s : State V Bit) (p : V → Physical.Code V)
     : Prop extends Forest c p where
  labeled : ∀ {x j}, (p x).2 = some j → s.labeled x = true
  dated : ∃ (r : ℕ) (d : V → ℕ),
    (∀ {x i}, p x = Physical.unit i → d i = r) ∧
      ∀ {x i j}, p x = (some i,some j) → d i < d j

theorem seed (c : Config V) (M : V → V → Bit) :
    Woods c (c.start M) Physical.unit where
  unique := by simp [Physical.unit]
  complete i _ := ⟨i,rfl⟩
  paired := by simp [Physical.unit]
  rank := ⟨fun _ => 0,by simp [Physical.unit]⟩
  labeled := by simp [Physical.unit]
  dated := ⟨0,fun _ => 0,by simp,by simp [Physical.unit]⟩

omit [DecidableEq V] in
theorem Woods.stable (w : Woods c s p) (mono : ∀ x, s.labeled x = true → t.labeled x = true) :
    Woods c t p where
  toForest := w.toForest
  labeled nz := mono _ (w.labeled nz)
  dated := w.dated

end GMP.Panels.Charted
