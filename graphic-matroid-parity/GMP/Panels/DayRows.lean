import GMP.Panels.RealFresh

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

open Commit Residue

def rowOf (Z : Positions (Row n m)) (c : Fin 2) (i : ℕ) : Row n m :=
  if c = 0 then (Z i).1 else (Z i).2

noncomputable def highAt (Z : Positions (Row n m)) (f : Half k) : h.Terminal :=
  h.upperPort (h.realToken (rowOf Z f.1 (f.2.val+1)))

noncomputable def lowAt (Z : Positions (Row n m)) (f : Half k) : h.Terminal :=
  h.lowerPort (h.realToken (rowOf Z f.1 f.2.val))

noncomputable def played (Z : Positions (Row n m)) : Residue.Day k → h.Terminal :=
  Sum.elim (h.highAt Z) (h.lowAt Z)

namespace Scene

variable {h} (P : h.Scene) {e f : h.Badge}

theorem adjacent (live : P.extant (i+1) e.row) (next : P.extant i f.row) :
    P.physical.A e f = P.A (h.upperPort e) (h.lowerPort f) :=
  ite_eq_left ⟨live.1,next.1,live.2.trans (congrArg Nat.succ next.2.symm)⟩

theorem pair_contact (live : P.extant (i+1) r) (next : P.extant i w) :
    P.physical.A (h.realToken r) (h.realToken w) =
      P.A (h.upperPort (h.realToken r)) (h.lowerPort (h.realToken w)) := by
  apply P.adjacent (i := i) <;> rw [h.real_row]
  · exact live
  exact next

namespace Day

variable {P} {Z : Positions (Row n m)} (Y : P.Day Z)
include Y

theorem row (c : Fin 2) (bound : i ≤ k+1) : P.extant i (rowOf Z c i) := by
  obtain ⟨l,r⟩ := Y.current bound
  rw [rowOf]; split
  · exact l
  exact r

theorem upper (c : Fin 2) (bound : i ≤ k+1) :
    P.extant i (h.realToken (rowOf Z c i)).row := by
  rw [h.real_row]
  exact Y.row c bound

theorem bands : Bands P.A h.age (h.highAt Z) (h.lowAt Z) := by
  refine ⟨P.good.symmetric,P.good.grades,fun f => ?_,fun f => ?_⟩
  · have eq := (Y.upper f.1 (i := f.2.val+1) f.2.isLt).2
    have age : h.age (h.highAt Z f) + h.rank (h.realToken (rowOf Z f.1 (f.2.val+1))).row = 2*k+2 :=
      h.upper_age (by omega) _
    rw [eq] at age
    omega
  have eq := (Y.upper f.1 (i := f.2.val) f.2.isLt.le).2
  rw [lowAt,lowerPort,h.lower_age,eq]

end Day
end Scene
end GMP.Panels.FrozenChart
