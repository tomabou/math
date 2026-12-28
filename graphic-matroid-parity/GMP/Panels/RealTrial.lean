import GMP.Panels.RealTokens

/-!
# Reading the original candidate opposite a fixed badge

The changing endpoint always contributes the outlet of its step.
The opposite endpoint may already have been realized.
-/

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

def faces (b : Bool) (r : Row n m) (i : h.Badge) :=
  P.on r ∧ P.on i.row ∧
    (if b then h.rank i.row = h.rank r+1 else h.rank r = h.rank i.row+1)

noncomputable def against (b : Bool) (r : Row n m) (i : h.Badge) (c : h.Terminal) :=
  if P.faces b r i then P.A (if b then h.upperPort i else h.lowerPort i) c else 0

noncomputable def trial (b : Bool) (r : Row n m) (i : h.Badge) :=
  match h.unpack r with
  | some (.inr d) => P.against b r i (h.outlet d.group d.step (symbol d.key))
  | _ => 0

theorem trial_at (read : h.unpack r = some (.inr d)) (b : Bool) (i : h.Badge) :
    P.trial b r i = P.against b r i (h.outlet d.group d.step (symbol d.key)) := by
  rw [trial,read]

theorem against_peer (live : P.on r) (mem : w ∈ P.peers r) (b : Bool) (i : h.Badge) (c) :
    P.against b w i c = P.against b r i c := by
  have on := ((P.peers_mem live).mp mem).2
  simp only [against,faces,P.peers_rank mem,live,on]

theorem trial_slot (live : P.on r) (read : h.unpack r = some (.inr d))
    (valid : h.copy d.group d.step q) (on : P.on (h.loc d.group d.step (second r) q))
    (b : Bool) (i : h.Badge) :
    P.trial b (h.loc d.group d.step (second r) q) i =
      P.against b r i (h.outlet d.group d.step (symbol q)) := by
  rw [P.trial_at (h.loc_read (h.ready read) valid),P.against_peer live (P.peers_add live read valid on)]

theorem swing (read : h.unpack e.row = some (.inr d))
    (side : b = true ↔ descends h e.row) (i : h.Badge) :
    strand P.physical.A b e i = P.against b e.row i
      (h.outlet d.group d.step (h.encoding d.group d.key e.actual)) := by
  cases b
  · change P.entry e i = _
    rw [entry,top_outlet read (mt side.mpr Bool.false_ne_true)]
    simp only [against,faces,Bool.false_eq_true,ite_false]
    exact if_congr Iff.rfl (P.good.symmetric _ _) rfl
  change P.entry i e = _
  rw [entry,bottom_outlet read (side.mp rfl)]
  simp only [against,faces,ite_true]
  exact if_congr (by tauto) rfl rfl

end Scene
end GMP.Panels.FrozenChart
