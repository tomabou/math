import GMP.Panels.RealPaired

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

theorem readsPath (api : P.Service E F) (permission : P.Permission)
    (aligned : P.Aligned) (fit : P.signals bits)
    (q : P.virtual.Path (k+1)) (top : h.central (q.pair (k+1)).1 (q.pair (k+1)).2) :
    ReadsPath E F h.namesAt P.physical (k+1) (h.book bits) h.order q.pair := by
  intro i less l joint
  obtain ⟨lev,lev'⟩ := q.level (i+1) less
  obtain ⟨live,_,_,_⟩ :=
    P.inspected (i₁ := (false,(q.pair (i+1)).1)) (i₂ := (false,(q.pair (i+1)).2))
      (j₁ := (true,l.1)) (j₂ := (true,l.2)) (d := i) joint.inlet (.inl ⟨lev,lev'⟩)
  refine ⟨fun mid => ?_,fun mid w chosen => ?_,fun equ => ?_,fun equ => ?_⟩
  · exact P.applies api permission fit _ (Nat.succ_pos i) less (fun e => (mid e).elim) lev lev'
  · have level := (P.signals_inherit fit live.1 chosen).2.2.trans lev
    exact P.applies api permission fit _ (Nat.succ_pos i) less (fun e => (mid e).elim) lev' level
  · have p : h.central (q.pair (i+1)).1 (q.pair (i+1)).2 := by rw [equ]; exact top
    exact P.applies api permission fit _ (Nat.succ_pos i) less
      (fun _ => (h.central_left p).2.1) lev' lev
  have p : h.central (q.pair (i+1)).1 (q.pair (i+1)).2 := by rw [equ]; exact top
  exact P.paired p aligned fit live.1
end Scene

end GMP.Panels.FrozenChart

