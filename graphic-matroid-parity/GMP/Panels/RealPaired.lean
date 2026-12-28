import GMP.Panels.RealShelf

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

variable {bits : Array Bool} {S : Type} {E : Staged S} {F : Funds S}
variable {i₁ i₂ j₁ j₂ : Commit.Index (numRows n m)}

def Aligned : Prop := ∀ r w, h.central r w → (P.on r ↔ P.on w)

theorem centre_value (top : h.central r w) : r.val = w.val-1 := by
  obtain ⟨d,_,rfl,rfl⟩ := top
  simp [position]

theorem centre_descending (top : h.central r w) : descends h r := by
  obtain ⟨left,right,_,_,d,read,read'⟩ := h.central_left top
  have limit := (h.ready read').2 right
  rw [descends_iff read,descending,left,eq_self,and_true]
  unfold lowExit
  unfold indexLevel inAltitude at limit
  omega

theorem centre_equivalent (top : h.central r w) {u : Row n m} (on : P.on r)
    (mem : u ∈ P.peers r) :
    P.physical.A (h.realToken u) = P.physical.A (h.token r) := by
  obtain ⟨same,next⟩ := (P.peers_mem on).mp mem
  have down := (same_descend same).mp (centre_descending top)
  have own : P.on (h.realToken u).row := by rw [h.real_row]; exact next
  have pos := h.central_left top
  obtain ⟨d,read⟩ := h.unpack_draft (r := u) (by rw [P.peers_rank mem,pos.2.2.1]; omega)
  have valid : r ∈ P.peers (h.realToken u).row := by
    rw [h.real_row,← P.peers_equal on next same]
    exact P.peers_self _
  apply Eq.symm
  apply P.peer_top own (d := d) _ _ valid
  · rw [h.real_row]; exact read
  rw [h.real_row]
  exact down

theorem centre_choice (top : h.central r w) (live : P.on r)
    (aligned : P.Aligned) {y : Row n m} (picked : y ∈ P.peers w) :
    ∃ u, h.central u y ∧ u ∈ P.peers r := by
  have other := (aligned _ _ top).mp live
  obtain ⟨left,right,_,_,d,lower,upper⟩ := h.central_left top
  have limit := (h.ready upper).2 right
  obtain ⟨q,valid,slot⟩ := P.peers_up other upper picked
  let e : h.Draft := ⟨d.group,d.step,q,d.live,valid⟩
  have eq : h.position (.inr e) true = y := by rw [← h.loc_eq,← right]; exact slot
  have top' : h.central (h.loc d.group d.step (second r) q) y :=
    ⟨e,limit,by rw [left,←h.loc_eq],eq⟩
  exact ⟨_,top',P.peers_add live lower valid
    ((aligned _ _ top').mpr (((P.peers_mem other).mp picked).2))⟩

theorem paired (top : h.central r w) (aligned : P.Aligned)
    (fit : P.signals bits) (live : P.on r) :
    Paired P.physical h.namesAt (h.book bits) h.order (r,w) := by
  intro y chosen
  have other := (aligned _ _ top).mp live
  obtain ⟨u,head,mem⟩ :=
    P.centre_choice top live aligned ((P.signals_chosen fit other).mp chosen)
  exact ⟨u,centre_value head,(P.signals_chosen fit live).mpr mem,P.centre_equivalent top live mem⟩
end Scene

end GMP.Panels.FrozenChart
