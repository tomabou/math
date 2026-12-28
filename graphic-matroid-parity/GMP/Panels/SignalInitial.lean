import GMP.Panels.SignalCopies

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

theorem left_on {A B : h.Badge} (live : P.physical.Possible A B) :
    P.on A.row := by
  obtain ⟨xs,w⟩ := live
  cases w with
  | leaf _ _ a => exact ((P.source_iff _).mp a).1
  | @up i j a b _ cross _ =>
    by_contra off
    exact cross (by
      change P.entry A a * _ = P.entry A b * _
      rw [P.off_up off,P.off_up off,zero_mul,zero_mul])

theorem virtual_on (m : P.virtual.Possible r w) : P.on r := P.left_on (P.restrict.possible m)

theorem equal_tint (active : P.on r) (next : P.on w) (eq : h.shade r = h.shade w) :
    P.virtual.A r = P.virtual.A w := by
  by_cases tied : h.tied r = true
  · obtain ⟨high,low⟩ := (h.tied_iff r).mp tied
    obtain ⟨_,_,⟨q,e,u,t⟩⟩ := h.shell_at high
    have read := (congrArg h.unpack u).symm.trans (h.loc_read t e)
    have same := (P.peers_mem active).mpr ⟨h.shade_eq eq,next⟩
    exact funext fun i => (congrFun (P.peer_top (e := h.token r) active read low same)
      (h.token i)).symm
  rw [h.singleton_of eq tied]

theorem accurate (guards : Board.Guards P.virtual P.initial) :
    Board.Accurate P.virtual P.initial := by
  refine ⟨fun _ _ eq => h.same_level (h.shade_eq eq),P.roots,
    fun _ _ _ route => (P.keeps _).mpr (P.virtual_on ⟨_,route⟩),?_,guards⟩
  intro a b left right eq _ _
  left
  rw [P.equal_tint ((P.keeps _).mp left) ((P.keeps _).mp right) eq]
  exact fun _ _ => rfl

end Scene

end GMP.Panels.FrozenChart
