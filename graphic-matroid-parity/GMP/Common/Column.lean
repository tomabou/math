import GMP.Common.ScanSignal

/-!
# Each active column has at most two names

The second name is either covered by a charged candidate or comes
from the high member of a forced comparison.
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

noncomputable def turned (r : Row n m) : SignalSpace n m :=
  match h.unpack r with
  | some (.inr D) =>
    if Scene.descends h r then h.stencil (h.inlet D.group D.step)
    else
      match D.group with
      | inl J => h.stencil (h.outlet (inl J) D.step (h.newSymbol D.key))
      | inr p => h.stencil (h.outlet (inr p) D.step (h.directVector p))
  | _ => 0

theorem turned_eq (rank : h.rank r = d+1) :
    h.turned r = h.stencil (h.upperPort (h.token r)) := by
  obtain ⟨D,read⟩ := h.unpack_draft (r := r) (by omega)
  simp only [turned,read]
  by_cases low : Scene.descends h r
  · rw [ite_eq_left low,Scene.top_inlet (e := h.token r) read low]
  rw [ite_eq_right low,Scene.top_outlet (e := h.token r) read low]
  rcases D with ⟨J|p,j,q,live,copy⟩ <;> cases q <;> rfl

def IndexedBy (R : ℕ → Node n m) :=
  ∀ (J : h.Peak) j x, h.scanned J j x → k < h.level x →
    ∃ i u v, h.Switch x i ∧ Original G s u ∧ Original G s v ∧
      h.BoundaryName R i x v ∧ h.coefficients (h.unitBasis x) = unitOf u + unitOf v

theorem indexed (ok : Valid h L) : ∃ R, h.IndexedBy R := by
  obtain ⟨R,key⟩ := h.high_names ok
  refine ⟨R,fun J j x scan gt => ?_⟩
  obtain ⟨i,v,w,first,_⟩ := h.scan_switch ok scan gt
  exact ⟨i,_,_,w,(key i x w v first).2⟩

namespace Bag

variable {h} (B : h.Bag) {ε : Bool} {R : ℕ → Node n m}

noncomputable def currentColumn (ε : Bool) (r : Row n m) :=
  if B.sense ε r then h.stencil (h.upperPort (h.token r)) else 0

def Labelled (R : ℕ → Node n m) (d : ℕ) (r : Row n m) (C : SignalSpace n m) :=
  ∃ u v, Original G s u ∧ Original G s v ∧ C = unitOf u + unitOf v ∧
    (v ≠ 0 → ∃ J, h.High J d r ∧
      (B.height J < d ∨ ∃ i ∈ B.demand d, v = num (R i)))

theorem basic (R d r) (one : h.OnePoint C) : B.Labelled R d r C := by
  obtain ⟨u,real,rfl⟩ := one
  exact ⟨u,0,real,.inl rfl,by funext y; simp,fun h => (h rfl).elim⟩

theorem paired_label (index : h.IndexedBy R) (high : h.High J d r)
    (scan : h.scanned J j x) (lvl : d + h.level x = 2*k+1)
    (permit : B.permits J x) (live : 0 < j) :
    B.Labelled R d r (h.stencil (h.outlet (inl J) j (h.unitBasis x))) := by
  have bound := h.rank_bound r
  have rank := high.2.1
  obtain ⟨i,u,v,on,a,b,name,eq⟩ := index J j x scan (by omega)
  rw [h.switch_stencil scan live]
  refine ⟨u,v,a,b,eq,fun nz => ⟨J,high,?_⟩⟩
  rcases lt_or_ge (B.height J) d with gap|paid
  · exact .inl gap
  exact .inr ⟨i,B.demand_iff.mpr ⟨J,B.candidate_of on lvl name nz scan.1 paid permit⟩,
    (h.at_marker on lvl name nz).2⟩

end Bag
end GMP.Panels.FrozenChart
