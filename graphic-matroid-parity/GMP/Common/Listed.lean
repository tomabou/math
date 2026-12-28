import GMP.Time.Search.Lineage
import GMP.Time.Search.Present

/-!
# Every labeled nonzero name still has a scan slot

Only the fresh tip and retiree are omitted by an insertion.
Both have zero code.
-/

namespace GMP.Panels.Charted

open GMP.Search GMP.Graphic UMP.HI UMP.HI.Config GMP.Search.Ordered.Input
open GMP.Search.Change (Action PhysicalMap)

variable {n m k : ℕ} {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {t w : State (Node n m) Bit} {p q : Change.PhysicalMap n m}
  {x y z : Node n m} {d : Change.Plan}
  {xs : List (Node n m)} {live : Node n m → Bool}

def Registered (t : State (Node n m) Bit) (p : PhysicalMap n m) :=
  ∀ x, t.labeled x = true → (p x).1 ≠ none → t.Listed x

theorem Registered.step (prev : Registered t p) (ok : valid A s t)
    (a : Action A s t k x y w d xs live)
    (stable : ∀ z, t.labeled z = true → q z = p z)
    (fresh : ∀ z ∈ xs, (q z).1 ≠ none → live z = true) : Registered w q := by
  intro z label nz
  rw [a.listed ok]
  cases prior : t.labeled z with
  | false =>
    have m := ((a.roster ok).exactNew _).mpr ⟨label,prior⟩
    exact .inr ⟨m,fresh z m nz⟩
  | true =>
    rw [stable _ prior] at nz
    exact .inl (prev z prior nz)

theorem nonzero_patch {V : Type} [DecidableEq V] {d : Step2 V} {r : V → Physical.Code V}
    {M N : V → V → Bit} {b z : V} {base : V → Bool}
    (ok : d.Valid base N) (nz : (Physical.patch d M r b z).1 ≠ none) :
    z ≠ d.g ∧ z ≠ d.tip := by
  constructor
  · rintro rfl
    rw [Physical.patch_g ok] at nz
    exact nz rfl
  rintro rfl
  rw [Physical.patch_tip ok] at nz
  exact nz rfl

end GMP.Panels.Charted
