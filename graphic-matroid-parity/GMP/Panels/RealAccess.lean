import GMP.Panels.RealTriangle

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

namespace Scene

variable {h} (P : h.Scene) {e f : h.Badge}

open Commit UMP.Root

variable {bits : Array Bool} {S : Type} {E : Entry S} {F : Funds S}
variable {i₁ i₂ j₁ j₂ : Commit.Index (numRows n m)}

/-- The three fixed names are the only actual entries that may be
inspected by a search of this list. Virtual names may vary freely. -/
structure Serving (E : Entry S) (F : Funds S)
    (w : Commit.Face (Commit.Index (numRows n m))) : Prop where
  full : ∀ d < k+1, ∀ i j : Commit.Index (numRows n m), P.on i.2 → h.rank i.2 = d+1 →
    P.on j.2 → h.rank j.2 = d → Preloaded w i → Preloaded w j →
    Reads E F h.namesAt P.physical d i j
  plain : ∀ d < k+1, ∀ (b : Bool) (r : Row n m) (i : Commit.Index (numRows n m)),
    3 ≤ (h.word r).kind → P.on r → P.on i.2 → (b = true ↔ descends h r) →
    h.rank r = (if b then d else d+1) → h.rank i.2 = (if b then d+1 else d) →
    Preloaded w i → TrialTouch E F d b (false,r) i (P.trial b r (h.namesAt.atFlag i))

/-- Preparing a face is charged once per successful call to resolve.
The prepared state is indexed by the face and only used for its scan. -/
def Service (A : Staged S) (F : Funds S) : Prop :=
  ∀ d < k+1, ∀ (b : Bool) (x y z : Commit.Index (numRows n m)),
    P.on x.2 → h.rank x.2 = (if b then d else d+1) →
    P.on y.2 → h.rank y.2 = (if b then d+1 else d) →
    P.on z.2 → h.rank z.2 = (if b then d+1 else d) →
    ∃ G, Primed A F G (k+1) (d,b,x,y,z) ∧ P.Serving A.entry G (d,b,x,y,z)

theorem address_row (i : Commit.Index (numRows n m)) :
    (h.namesAt.atFlag i).row = i.2 := by
  rw [Names.atFlag]
  split
  · exact h.real_row _
  rfl

theorem entry_focus
    (nz : P.physical.A (h.namesAt.atFlag i₁) (h.namesAt.atFlag j₁) ≠ 0) :
    P.on i₁.2 ∧ P.on j₁.2 ∧ h.rank i₁.2 = h.rank j₁.2 + 1 := by
  have f := P.focus nz
  rwa [address_row,address_row] at f

abbrev extant (d : ℕ) (r : Row n m) := P.on r ∧ h.rank r = d

theorem inspected {d : ℕ}
    (cross : UMP.Root.Cross (P.physical.A (h.namesAt.atFlag i₁)) (P.physical.A (h.namesAt.atFlag i₂))
      (h.namesAt.atFlag j₁) (h.namesAt.atFlag j₂))
    (up : h.rank i₁.2 = d+1 ∧ h.rank i₂.2 = d+1 ∨ h.rank j₁.2 = d ∧ h.rank j₂.2 = d) :
    P.extant (d+1) i₁.2 ∧ P.extant (d+1) i₂.2 ∧ P.extant d j₁.2 ∧ P.extant d j₂.2 := by
  unfold UMP.Root.Cross at cross
  by_cases z : P.physical.A (h.namesAt.atFlag i₁) (h.namesAt.atFlag j₁) *
      P.physical.A (h.namesAt.atFlag i₂) (h.namesAt.atFlag j₂) = 0
  · rw [z] at cross
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp (Ne.symm cross)
    obtain ⟨i,ℓ,e⟩ := P.entry_focus a
    obtain ⟨j,r,f⟩ := P.entry_focus b
    exact ⟨⟨i,by omega⟩,⟨j,by omega⟩,⟨r,by omega⟩,⟨ℓ,by omega⟩⟩
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp z
  obtain ⟨i,r,e⟩ := P.entry_focus a
  obtain ⟨j,ℓ,f⟩ := P.entry_focus b
  exact ⟨⟨i,by omega⟩,⟨j,by omega⟩,⟨r,by omega⟩,⟨ℓ,by omega⟩⟩

theorem Serving.cell {P : h.Scene} {w : Commit.Face (Commit.Index (numRows n m))}
    (api : P.Serving E F w) {d : ℕ}
    (limit : d < k+1) (top : P.extant (d+1) i₁.2) (bottom : P.extant d j₁.2)
    (a : Preloaded w i₁) (b : Preloaded w j₁) :
    Reads E F h.namesAt P.physical d i₁ j₁ :=
  api.full _ limit _ _ top.1 top.2 bottom.1 bottom.2 a b
end Scene

end GMP.Panels.FrozenChart
