import GMP.Panels.KeySupport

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


noncomputable def chop (_h : FrozenChart G s t k a) (P : Node n m → Prop) (C : SignalSpace n m)
    (x : Node n m) := if P (t.block x) then C x else 0

theorem killed_chop (P : Node n m → Prop) (kill : h.Killed C) : h.Killed (h.chop P C) := by
  intro e me
  have eq (x : Node n m) : Pf.contact t e.1 x * h.chop P C x =
      if P (t.block e.1) then Pf.contact t e.1 x * C x else 0 := by
    by_cases hit : Adj t.A e.1 x
    · rw [(h.tips _ me).2.1 _ hit,chop]
      split <;> simp
    have no : Pf.contact t e.1 x = 0 := Physical.zero hit
    simp [no]
  rw [Harmonic.face]
  simp only [eq]
  by_cases p : P (t.block e.1)
  · simp only [p,↓reduceIte]
    exact kill e me
  simp [p]

namespace Bag

variable {h} (B : h.Bag)

theorem chop_here (P : Node n m → Prop) (here : B.Here C) : B.Here (h.chop P C) := by
  intro x nz
  apply here
  simp only [chop,ite_ne_right_iff] at nz
  exact nz.2

theorem local_iff (mx : x ∈ B.U) (J : h.Peak) :
    x ∈ B.localPositions J ↔ t.block x = h.bud J.val := by
  rcases mem_union.mp mx with p|z
  · obtain ⟨i,mi,b,rfl⟩ := h.original_iff.mp p
    simp [localPositions,h.original_real,mi,h.mem_pair (h.peak J) i b,
      h.mem_top (h.peak J),h.vertex_not_bud (h.peak J)]
  obtain ⟨i,_,rfl⟩ := mem_image.mp z
  have away : t.block (unitRow m (2*m+n) i) ≠ h.bud J.val :=
    fun e => h.outside_source (h.peak J) i ((h.mem_top (h.peak J)).mpr
      ⟨e,h.source_not_bud (h.peak J) _⟩)
  rw [iff_false_intro away]
  simp [localPositions,h.original_iff,unitRow]

end Bag

end GMP.Panels.FrozenChart
