import GMP.Panels.SignalGate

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

theorem peer_exit_row (stable : P.Supported) (live : P.on e.row)
    (read : h.unpack e.row = some (.inr d)) (low : descends h e.row) (i : h.Badge) :
    P.entry i e = ∑ w ∈ P.peers e.row, P.weights e w * P.entry i (h.token w) := by
  by_cases permitted : P.on i.row ∧ h.rank i.row = h.rank e.row + 1
  · have start : P.entry i e =
        P.A (h.upperPort i) (h.outlet d.group d.step (h.encoding d.group d.key e.actual)) := by
      rw [entry,ite_eq_left ⟨permitted.1,live,permitted.2⟩,bottom_outlet read low]
    rw [start,h.spread_line P.good _ _ (h.genuine_signal _ _ _)]
    symm
    apply P.sum_use stable live read (fun w => P.entry i (h.token w))
    intro q valid on
    have level := P.peers_rank (P.peers_add live read valid on)
    have adj := permitted.2.trans (congrArg Nat.succ level.symm)
    simp only [entry,token,lowerPort,h.lower_at (h.ready read) valid,
      standard_signal,south,(descends_iff read).mp low,ite_true]
    exact ite_eq_left ⟨permitted.1,on,adj⟩
  have zero (w : h.Badge) (atLevel : h.rank w.row = h.rank e.row) :
      P.entry i w = 0 :=
    ite_eq_right fun bad => permitted ⟨bad.1,bad.2.2.trans (congrArg Nat.succ atLevel)⟩
  rw [zero e rfl]
  exact (sum_eq_zero fun w m => by rw [zero _ (P.peers_rank m),mul_zero]).symm

theorem peer_exit_column (stable : P.Supported) (live : P.on e.row)
    (read : h.unpack e.row = some (.inr d)) (high : ¬descends h e.row) (i : h.Badge) :
    P.entry e i = ∑ w ∈ P.peers e.row, P.weights e w * P.entry (h.token w) i := by
  by_cases permitted : P.on i.row ∧ h.rank e.row = h.rank i.row + 1
  · have start : P.entry e i =
        P.A (h.lowerPort i) (h.outlet d.group d.step (h.encoding d.group d.key e.actual)) := by
      rw [entry,ite_eq_left ⟨live,permitted.1,permitted.2⟩,top_outlet read high,P.good.symmetric]
    rw [start,h.spread_line P.good _ _ (h.genuine_signal _ _ _)]
    symm
    apply P.sum_use stable live read (fun w => P.entry (h.token w) i)
    intro q valid on
    have level := P.peers_rank (P.peers_add live read valid on)
    have adj := level.trans permitted.2
    simp only [entry,token,upperPort,h.upper_at (h.ready read) valid,
      standard_signal,north,mt (descends_iff read).mpr high,ite_false]
    rw [ite_eq_left ⟨on,permitted.1,adj⟩,P.good.symmetric]
  have zero (w : h.Badge) (atLevel : h.rank w.row = h.rank e.row) :
      P.entry w i = 0 :=
    ite_eq_right fun bad => permitted ⟨bad.2.1,atLevel.symm.trans bad.2.2⟩
  rw [zero e rfl]
  exact (sum_eq_zero fun w m => by rw [zero _ (P.peers_rank m),mul_zero]).symm

end Scene

end GMP.Panels.FrozenChart

