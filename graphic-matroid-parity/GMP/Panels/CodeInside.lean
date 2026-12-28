import GMP.Panels.CodeLevels

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}


theorem inward (hi : i < h.family.size) (me : e ∈ t.dummy)
    (mb : e.2 ∈ h.members i) (hit : Adj t.A e.1 x) : x ∈ h.members i := by
  have ne : e ≠ (h.tip i,h.bud i) := by
    rintro rfl
    exact (h.split hi).2.2 mb
  have mt := (h.paired hi me ne).mpr mb
  rcases h.walls.fence _ (h.frame.date.member hi) _ me mt _ hit with left|rfl
  · exact left
  exact mb

theorem arc_inside (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    {v : Node n m} (l : (h.code x).2 = some v) (r : (h.code y).1 = some v)
    (m : y ∈ h.members i) : x ∈ h.members i := by
  let out := fun z => if z ∈ h.members i then 0 else 1
  have le (e) (me : e ∈ t.dummy) (z) (hit : Adj t.A e.1 z) : out z ≤ out e.2 := by
    unfold out
    by_cases b : e.2 ∈ h.members i
    · simp [b,h.inward hi.1 me b hit]
    simp only [b,↓reduceIte]
    split <;> omega
  obtain ⟨y',e,ord⟩ := Charted.ascends run out le _ _ l
  obtain rfl := (h.codeForest run).unique e r
  by_contra no
  simp [out,m,no] at ord

end GMP.Panels.FrozenChart

