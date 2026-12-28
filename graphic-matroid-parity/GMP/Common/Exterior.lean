import GMP.Common.SingleHigh

/-!
# Unpaired names outside the positive shells

A replacement at an exterior position could only move to the
position itself. The strict order of the replacement forest
excludes a loop.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

def ExteriorPosition (x : Node n m) := ∀ j, h.Outer j → x ∉ h.members j

theorem exterior_single (run : Change.Lineage G.matrix s t h.code)
    (outside : h.ExteriorPosition x) : (h.code x).2 = none := by
  by_contra second
  obtain ⟨u,second⟩ := Option.ne_none_iff_exists'.mp second
  obtain ⟨F,tag⟩ := Charted.tagged run
  let P := fun z => z = x
  have close (e) (me : e ∈ t.dummy) (_ : F e = u) (z) (eq : P z)
      (hit : Adj t.A e.1 z) : P e.2 := by
    change z = x at eq
    subst z
    obtain ⟨K,m,a,_⟩ := h.guarded.attached _ me
    obtain ⟨j,hj,sub⟩ := h.raw_outer m
    exact ((h.walls.fence _ m _ me a x hit).resolve_left (fun l => outside j hj (sub l))).symm
  obtain ⟨z,key,eq⟩ := tag u P close x second rfl
  change z = x at eq
  subst z
  obtain ⟨order,rank⟩ := (h.codeForest run).rank
  have both : h.code x = (some u,some u) := Prod.ext key second
  exact (Nat.lt_irrefl _ (rank both))

def OnePoint (_h : FrozenChart G s t k a) (C : SignalSpace n m) :=
  ∃ u, Original G s u ∧ C = unitOf u

theorem one_zero : h.OnePoint 0 :=
  ⟨0,.inl rfl,funext fun x => (unitOf_zero x).symm⟩

theorem one_empty : h.OnePoint (h.coefficients 0) := by
  rw [show h.coefficients 0 = 0 by ext; simp [coefficients]]
  exact h.one_zero

theorem one_exterior (run : Change.Lineage G.matrix s t h.code)
    (outside : h.ExteriorPosition x) (real : t.known x = true ∨ (config G.matrix s).real x = true) :
    h.OnePoint (h.coefficients (atom x)) := by
  rw [h.singleton_value]
  have second := h.exterior_single run outside
  cases first : (h.code x).1 with
  | none => exact ⟨0,.inl rfl,by funext u; simp [glyph,first,second]⟩
  | some v =>
    refine ⟨num v,.inr ⟨v,rfl,?_⟩,?_⟩
    · cases known : t.known x with
      | true => exact h.physical.origin _ known _ (.inl first)
      | false =>
        have eq : x = v := Option.some.inj
          ((congrArg Prod.fst (h.physical.unknown x known)).symm.trans first)
        exact eq ▸ real.resolve_left (by simp [known])
    funext u
    simp [glyph,first,second,atom]

end GMP.Panels.FrozenChart
