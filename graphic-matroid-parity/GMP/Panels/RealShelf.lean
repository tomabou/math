import GMP.Panels.RealAccess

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

theorem applies (api : P.Service E F) (permission : P.Permission) (fit : P.signals bits)
    (V : Window (Row n m)) (pos : 0 < V.1) (bound : V.1 ≤ k+1)
    (central : V.1 = k+1 → second r = true)
    (rank : h.rank r = V.1) (mate : h.rank V.2.1.2 = V.1) :
    Applies E F h.namesAt P.physical (k+1) (h.book bits) h.order V r := by
  intro ready
  have down : h.rank r = V.1-1+1 ∧ h.rank V.2.1.2 = V.1-1+1 := by omega
  obtain ⟨live,other,x,y⟩ :=
    P.inspected (i₁ := (false,r)) (i₂ := V.2.1) (j₁ := (true,V.2.2.1.1)) (j₂ := (true,V.2.2.1.2))
      (d := V.1-1) ready.inlet (.inl down)
  have high (hard : ¬ (h.book bits).simple r.val) : 3 ≤ (h.word r).kind := by
    rw [Book.simple,h.book_info] at hard
    exact Nat.le_of_not_gt hard
  have shape (_ : ¬ (h.book bits).simple r.val)
      (d : (h.book bits).row r.val = true) : V.1 < k+1 := by
    exact bound.lt_of_ne fun eq =>
      (Ne.symm Bool.false_ne_true) ((central eq).symm.trans (((row_bit r bits).mp d).2))
  refine ⟨?_,shape,fun hard => h.book_lists bits (high hard),fun hard => ?_⟩
  · intro low
    rw [Book.simple,h.book_info] at low
    exact (ite_eq_left low : h.realToken r = h.token r)
  have tri := P.triangular permission fit live.1 (high hard)
  cases side : (h.book bits).row r.val
  · have lim : V.1-1 < k+1 := by omega
    obtain ⟨G,warm,localRead⟩ :=
      api _ lim false V.2.1 (true,V.2.2.1.1) (true,V.2.2.1.2)
        other.1 other.2 x.1 x.2 y.1 y.2
    rw [side] at tri
    refine ⟨G,_,warm,tri,?_⟩
    intro w mw
    have mem := (P.signals_mem fit live.1).mp mw
    obtain ⟨same,on⟩ := ((P.peers_mem live.1).mp mem)
    have eq := (P.peers_rank mem).trans rank
    have hardW := (h.high_iff same).mp (high hard)
    have form := (row_bit r bits).trans (same_descend same)
    rw [side] at form
    have ext : h.rank w = V.1-1+1 := eq.trans (by omega)
    exact ⟨localRead.plain _ lim false w (true,V.2.2.1.1) hardW on x.1 form ext x.2
        (.inr (.inr (.inl rfl))),
      localRead.plain _ lim false w (true,V.2.2.1.2) hardW on y.1 form ext y.2
        (.inr (.inr (.inr rfl))),
      localRead.cell lim other x (.inr (.inl rfl)) (.inr (.inr (.inl rfl))),
      localRead.cell lim other y (.inr (.inl rfl)) (.inr (.inr (.inr rfl)))⟩
  have lim := shape hard side
  obtain ⟨u,v,_,_⟩ :=
    P.inspected (i₁ := (false,V.2.2.2.1)) (i₂ := (false,V.2.2.2.2))
      (j₁ := (false,r)) (j₂ := V.2.1) (d := V.1) (ready.outlet lim) (.inr ⟨rank,mate⟩)
  have adj : P.extant V.1 V.2.1.2 := ⟨other.1,mate⟩
  obtain ⟨G,warm,localRead⟩ :=
    api _ lim true V.2.1 (false,V.2.2.2.1) (false,V.2.2.2.2)
      other.1 mate u.1 u.2 v.1 v.2
  rw [side] at tri
  refine ⟨G,_,warm,tri,?_⟩
  intro w mw
  have mem := (P.signals_mem fit live.1).mp mw
  obtain ⟨same,on⟩ := (P.peers_mem live.1).mp mem
  have eq := (P.peers_rank mem).trans rank
  have hardW := (h.high_iff same).mp (high hard)
  have form := (row_bit r bits).trans (same_descend same)
  rw [side] at form
  exact ⟨localRead.plain _ lim true w (false,V.2.2.2.1) hardW on u.1 form eq u.2 (.inl rfl),
    localRead.plain _ lim true w (false,V.2.2.2.2) hardW on v.1 form eq v.2 (.inl rfl),
    localRead.cell lim u adj (.inl rfl) (.inr (.inl rfl)),
    localRead.cell lim v adj (.inl rfl) (.inr (.inl rfl))⟩
end Scene

end GMP.Panels.FrozenChart
