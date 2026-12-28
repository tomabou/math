import GMP.Panels.SignalCopies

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

def available (J : h.Peak) (j : ℕ) (b : Bool) (q : Option (Node n m)) :=
  P.on (h.loc (.inl J) j b q)

/-- In each shell the current permission predicate is constant on
the visible support represented by an allowed unit. -/
structure Permission (P : h.Scene) : Prop where
  zero : ∀ J j b, h.readyAt (.inl J) j b → ∀ x, h.scanned J j x →
    P.available J j b (some x) → P.available J j b none
  region : ∀ J j b, h.readyAt (.inl J) j b → ∀ x y, h.scanned J j x →
    P.available J j b (some x) → h.Together x y → P.available J j b (some y)
  same : ∀ J j b, h.readyAt (.inl J) j b → ∀ x y, h.scanned J j x → h.scanned J j y →
    P.available J j b (some x) →
    (h.visible J.val (h.active J.val x)).coeff y ≠ 0 → P.available J j b (some y)

variable {P}

theorem Permission.projection (U : P.Permission) (ok : h.readyAt (.inl J) j b)
    (sc : h.scanned J j x) (on : P.available J j b (some x)) {y}
    (nz : h.mass (h.projected J.val (h.active J.val x)) (some y) ≠ 0) :
    h.scanned J j y ∧ P.available J j b (some y) := by
  have top := (h.level_of_scan sc).trans sc.2.2
  have sy := h.support_readable J top nz
  have me := h.named_mass nz
  exact ⟨sy,U.same _ _ _ ok x y sc sy on (h.open_visible me.1 me.2)⟩

theorem Permission.shell (U : P.Permission) (ok : h.readyAt (.inl J) j b)
    (key : h.copy (.inl J) j q) (on : P.available J j b q) (f : Bool)
    (u : Option (Node n m)) (nz : h.blend (.inl J) (h.encoding (.inl J) q f) u ≠ 0) :
    h.copy (.inl J) j u ∧ P.available J j b u := by
  rcases u with _|y
  · refine ⟨trivial,?_⟩
    cases q with
    | none => exact on
    | some x => exact U.zero _ _ _ ok x key on
  obtain ⟨z,old,near⟩ := h.named_new (C := h.encoding (.inl J) q f) (y := y) nz
  have e := h.named_mass old
  cases q with
  | none =>
    cases f <;> exact (e.1 rfl).elim
  | some x =>
    cases f with
    | true =>
      obtain ⟨sz,oz⟩ := U.projection ok key on old
      exact ⟨near.scanned sz,U.region _ _ _ ok z y sz oz near⟩
    | false =>
      have aligned := (h.basis_ok.share x z e.1).trans near
      exact ⟨aligned.scanned key,U.region _ _ _ ok x y key on aligned⟩

theorem Permission.supported (U : P.Permission) : P.Supported := by
  intro e d live read u nz
  obtain ⟨J|p,j,q,l,key⟩ := d
  · have on : P.available J j (second e.row) q := Eq.mpr (congrArg P.on (h.at_loc read)) live
    exact U.shell (h.ready read) key on e.actual u nz
  have eq : q = none := by cases q <;> trivial
  subst q
  have eq' : u = none := by
    by_contra no
    exact nz (ite_eq_right no)
  subst u
  exact ⟨trivial,Eq.mpr (congrArg P.on (h.at_loc read)) live⟩

end Scene

end GMP.Panels.FrozenChart
