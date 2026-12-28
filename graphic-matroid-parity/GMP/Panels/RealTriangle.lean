import GMP.Panels.RealEarlier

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

open Commit

variable {bits : Array Bool}

theorem triangular (permission : P.Permission) (fit : P.signals bits)
    (live : P.on r) (high : 3 ≤ (h.word r).kind) :
    Triangular P.physical.A h.namesAt ((h.book bits).row r.val) r
      (permitted (h.book bits).2 (h.order r)) (P.trial ((h.book bits).row r.val)) := by
  refine ⟨P.signals_current fit live,fun w mem => ?_,fun us w vs split => ?_,fun V side hit => ?_⟩
  rotate_left 2
  · obtain ⟨w,mem,yes⟩ := P.seed_trial permission live high V
      (by rw [side]; exact row_bit r bits) hit
    exact ⟨w,(P.signals_mem fit live).mpr mem,by rw [← side]; exact yes⟩
  · exact P.fixed_entry live high ((P.signals_mem fit live).mp mem) _ (row_bit r bits)
  have visible := P.signals_mem (w := w) fit live
  rw [split,List.mem_append,List.mem_cons] at visible
  have mem := visible.mp (.inr (.inl rfl))
  obtain ⟨same,on⟩ := (P.peers_mem live).mp mem
  have active : P.peers w = (us ++ w :: vs).toFinset := by
    rw [← P.peers_equal live on same,← split]
    ext i
    rw [List.mem_toFinset,P.signals_mem fit live]
  have nd : (us ++ w :: vs).Nodup := by
    rw [← split]
    exact (h.order_nodup r).filter _
  have fresh : w ∉ us.toFinset :=
    fun mw => (List.nodup_append.mp nd).2.2 _ (List.mem_toFinset.mp mw) w (List.mem_cons_self) rfl
  have ord : (us ++ w :: vs).Pairwise (fun i u => h.keyOrder (h.keyAt i) (h.keyAt u)) := by
    rw [← split]
    exact List.Pairwise.filter _ (h.ordered r)
  have later := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1
  exact P.score_earlier permission on ((h.high_iff same).mp high) active fresh later _
    ((row_bit r bits).trans (same_descend same))
end Scene

end GMP.Panels.FrozenChart

