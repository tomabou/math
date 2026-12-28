import GMP.Panels.SignalWeight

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

theorem descends_iff (read : h.unpack r = some (.inr d)) :
    descends h r ↔ h.descending d.group d.step (second r) := by
  rw [descends,h.word_of read,descending]
  exact and_congr_left' (h.draft_level d).2

theorem bottom_inlet (read : h.unpack e.row = some (.inr d)) (high : ¬descends h e.row) :
    h.lowerPort e = h.inlet d.group d.step := by
  have no := mt (descends_iff read).mpr high
  rw [lowerPort,lowerFace,read]
  exact ite_eq_right no

theorem bottom_outlet (read : h.unpack e.row = some (.inr d)) (low : descends h e.row) :
    h.lowerPort e =
      h.outlet d.group d.step (h.encoding d.group d.key e.actual) := by
  rw [lowerPort,lowerFace,read]
  exact ite_eq_left ((descends_iff read).mp low)

theorem top_inlet (read : h.unpack e.row = some (.inr d)) (low : descends h e.row) :
    h.upperPort e = h.inlet d.group d.step := by
  rw [upperPort,upper,read]
  exact ite_eq_left ((descends_iff read).mp low)

theorem top_outlet (read : h.unpack e.row = some (.inr d)) (high : ¬descends h e.row) :
    h.upperPort e =
      h.outlet d.group d.step (h.encoding d.group d.key e.actual) := by
  rw [upperPort,upper,read]
  exact ite_eq_right (mt (descends_iff read).mpr high)

theorem peer_top (live : P.on e.row) (read : h.unpack e.row = some (.inr d))
    (low : descends h e.row) (mem : w ∈ P.peers e.row) :
    P.entry (h.token w) = P.entry e := by
  obtain ⟨q,t,rfl⟩ := P.peers_up live read mem
  have on := ((P.peers_mem live).mp mem).2
  have upper : h.upper (h.loc _ _ (second e.row) q) false = h.inlet d.group d.step :=
    (h.upper_at (h.ready read) t false).trans (ite_eq_left ((descends_iff read).mp low))
  funext x
  simp only [entry,token,upperPort,upper,on,live,P.peers_rank mem]
  have eq := top_inlet (e := e) read low
  exact if_congr Iff.rfl (congrArg (fun y => P.A y (h.lowerPort x)) eq.symm) rfl

theorem peer_bottom (live : P.on e.row) (read : h.unpack e.row = some (.inr d))
    (high : ¬descends h e.row) (mem : w ∈ P.peers e.row) (x : h.Badge) :
    P.entry x (h.token w) = P.entry x e := by
  obtain ⟨q,t,rfl⟩ := P.peers_up live read mem
  have on := ((P.peers_mem live).mp mem).2
  have lower : h.lowerFace (h.loc _ _ (second e.row) q) false = h.inlet d.group d.step :=
    (h.lower_at (h.ready read) t false).trans (ite_eq_right (mt (descends_iff read).mpr high))
  simp only [entry,token,lowerPort,lower,on,live,P.peers_rank mem]
  have eq := bottom_inlet (e := e) read high
  exact if_congr Iff.rfl (congrArg (P.A (h.upperPort x)) eq.symm) rfl

end Scene

end GMP.Panels.FrozenChart

