import GMP.Panels.FutureMass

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

namespace Forecast

variable {h} {B : h.Bag} (f : B.Forecast D Q)


abbrev Extra (B : h.Bag) (Q : UMP.Selection m) :=
  Slots (fun g => h.lengths Q g - B.count g)

abbrev Fresh (B : h.Bag) (D : Finset (Fin n)) := ↥(D \ B.spent)

noncomputable def step (i : Extra B Q) := B.count i.1 + i.2.val + 1

noncomputable def offer : h.Offers (Extra B Q) (Fresh B D) where
  group i := i.1
  step i := step i
  vector i := addition h Q i.1 (step i)
  src z := ⟨z.val,f.sub (mem_sdiff.mp z.property).1⟩

theorem bounds (i : Extra B Q) : B.count i.1 < step i ∧ step i ≤ h.lengths Q i.1 := by
  have z : i.2.val < h.lengths Q i.1 - B.count i.1 := i.2.isLt
  unfold step
  omega

theorem permitted (ε : Bool) : (offer f).Permitted B ε := by
  have ok (i : Extra B Q) := live f ((Nat.zero_le _).trans_lt (bounds i).1) (bounds i).2
  refine ⟨ok,fun i => genuine (ok i) (bounds i).2,fun i => (bounds i).1,?_,
    fun i _ nz => visible f (bounds i).1 nz⟩
  intro z
  exact mem_sdiff.mpr ⟨((offer f).src z).property,(mem_sdiff.mp z.property).2⟩

end Forecast
end GMP.Panels.FrozenChart
