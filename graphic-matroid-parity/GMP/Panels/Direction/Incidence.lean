import GMP.Panels.Direction.Lineage

/-!
# Physical incidence of individual units

Except possibly for the bud, every term of the inverse expression
is cheap enough to vanish against an exterior row at the
predecessor level. A surviving bud has coefficient one.
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack


namespace Held

theorem term (lib : Valid h L) (book : Tracks h O) (a : Held h O J x v)
    (l : h.pathMark x y ≠ 0) :
    t.block y = h.bud J.val ∧
      (h.level y + h.level v + 2 ≤ 2*k+1 ∨ y = h.bud J.val ∧ h.level v = h.base J.val) := by
  have major := h.primary x a.real
  have block := (h.mark_block lib.lineage major l).trans a.block
  have nz := (h.mark_decomposes lib.lineage major).2 _ l
  obtain ⟨ls,walk⟩ := lib.real a.real
  have owner (z) (u : Physical.Uses (h.code y) z) : O z = some v :=
    (linked_walk book walk ((lib.path_iff walk y).mp l) u).same.symm.trans a.anchor
  refine ⟨block,?_⟩
  rcases (h.in_block (h.peak J)).mp block with mz|rfl
  · obtain ⟨z,q⟩ : ∃ z, glyph (h.code y) z ≠ 0 := by
      by_contra! no
      exact nz (funext no)
    have use := glyph_uses q
    exact .inl (occurs_in book (owner z use) use (J:=J) mz).2
  obtain ⟨z,code,parent⟩ := book.pending (h.pending (h.peak J)).1
  have eq := owner z (by rw [code,Physical.uses_unit])
  have e : v = t.parent (h.bud J.val) := Option.some.inj (eq.symm.trans parent)
  exact .inr ⟨rfl,(h.labelled (book.discovered a.anchor).listed).trans
    ((congrArg _ e).trans (h.pending (h.peak J)).2.symm)⟩

theorem scope (lib : Valid h L) (book : Tracks h O) (a : Held h O J x v)
    (l : h.pathMark x y ≠ 0) :
    h.level y + h.level v ≤ 2*k+1 := by
  rcases (term lib book a l).2 with le|⟨rfl,e⟩
  · omega
  rw [h.bud_level (h.peak J),e]
  have := h.start_le (h.peak J)
  omega

theorem restored (lib : Valid h L) (a : Held h O J x v) :
    h.coefficients (h.pathMark x) = atom x :=
  (h.mark_decomposes lib.lineage (h.primary x a.real)).1

theorem idle (lib : Valid h L) (a : Held h O J x v)
    (zero : B.count (.inl J) = 0) (l : h.pathMark x y ≠ 0) : B.UntouchedBlock y := by
  intro z mz eq
  have atJ := (h.mark_block lib.lineage (h.primary x a.real) l).trans a.block
  exact (hits_peak mz (J:=J) (eq.symm.trans atJ)).ne' zero

end Held

end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack


namespace Held

/-- The common predecessor either lies strictly inside this shell or
has the entrance level and sees the bud in the inverse expression. -/
theorem split (lib : Valid h L) (book : Tracks h O) (a : Held h O J x v) :
    (h.base J.val < h.level v ∧ ∃ j, 0 < j ∧ h.scanned J j v) ∨
      h.level v = h.base J.val ∧ h.pathMark x (h.bud J.val) ≠ 0 := by
  have hit := anchor_hit book a.anchor
  have nz : glyph (h.code v) ≠ 0 := by
    intro nil
    exact hit (by simp [nil])
  rw [← a.restored lib,flatten] at hit
  obtain ⟨z,_,atZ⟩ := exists_ne_zero_of_sum_ne_zero hit
  have l := left_ne_zero_of_mul atZ
  obtain ⟨atJ,lim⟩ := a.term lib book l
  rcases lim with le|⟨rfl,eq⟩
  · have block : t.block z = t.block v := by
      by_contra ne
      exact right_ne_zero_of_mul atZ (contact_zero ne (by omega))
    have mx := (h.in_block (h.peak J)).mp (block.symm.trans atJ)
    have inside : v ∈ h.members J.val := mx.resolve_right (by
      intro eq
      have lab := (book.discovered a.anchor).listed
      rw [eq,(h.pending (h.peak J)).1.2] at lab
      contradiction)
    obtain ⟨j,pos,sc⟩ := live_interior lib (J:=J) inside nz
    exact .inl ⟨by rw [sc.2.2]; omega,j,pos,sc⟩
  exact .inr ⟨eq,l⟩

theorem inside (lib : Valid h L) (book : Tracks h O) (a : Held h O J x v)
    (ne : h.level v ≠ h.base J.val) :
    h.base J.val < h.level v ∧ ∃ j, 0 < j ∧ h.scanned J j v :=
  (a.split lib book).resolve_right (fun q => ne q.1)

theorem bud (lib : Valid h L) (book : Tracks h O) (a : Held h O J x v)
    (eq : h.level v = h.base J.val) :
    h.pathMark x (h.bud J.val) = 1 :=
  Pf.nonzero _ ((a.split lib book).resolve_left fun q => q.1.ne eq.symm).2

theorem unchanged (lib : Valid h L) (book : Tracks h O) (a : Held h O J x v)
    (zero : B.count (.inl J) = 0) (f : B.AtRest c) (low : h.age c ≤ h.level v)
    (early : h.age c = h.level v → h.level v ≠ h.base J.val) :
    atom x ⬝ᵥ B.current *ᵥ h.stencil c = atom x ⬝ᵥ h.K0 *ᵥ h.stencil c := by
  rw [← a.restored lib,flatten,flatten]
  refine sum_congr rfl fun y _ => ?_
  by_cases nil : h.pathMark x y = 0
  · simp [nil]
  rw [current_raw lib (a.idle lib zero nil) f]
  rcases (a.term lib book nil).2 with le|⟨rfl,e⟩
  · omega
  have := a.scope lib book nil
  have ne : h.age c ≠ h.level v := fun eq => early eq e
  omega

end Held

end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack


namespace Held

theorem prior (lib : Valid h L) (book : Tracks h O) (a : Held h O J x v)
    (zero : B.count (.inl J) = 0) (f : B.AtRest c)
    (lo : h.age c ≤ k) (lt : h.age c < h.level v) :
    atom x ⬝ᵥ B.current *ᵥ h.stencil c = 0 :=
  (a.unchanged lib book zero f lt.le (fun eq => (lt.ne eq).elim)).trans
    (earlier_miss book a.anchor f.1 lo lt)

theorem exterior (lib : Valid h L) (book : Tracks h O) (a : Held h O J x v)
    (zero : B.count (.inl J) = 0) (f : B.AtRest c) (grade : h.age c = h.level v)
    (ext : ∀ y, h.ordinarySignal c y ≠ 0 → t.block y ≠ h.bud J.val) :
    atom x ⬝ᵥ B.current *ᵥ h.stencil c = if h.level v = h.base J.val then
      glyph (h.code (h.bud J.val)) ⬝ᵥ B.current *ᵥ h.stencil c else 0 := by
  have vanished (z) (l : h.pathMark x z ≠ 0) (small : h.level z + h.level v + 2 ≤ 2*k+1) :
      glyph (h.code z) ⬝ᵥ B.current *ᵥ h.stencil c = 0 := by
    have lt : h.level z + h.age c < 2*k+1 := by omega
    rw [current_raw lib (a.idle lib zero l) f lt]
    exact raw_low (fun y ny eq => ext y ny (eq.symm.trans (a.term lib book l).1)) lt
  rw [← a.restored lib,flatten]
  split
  · next eq =>
    rw [sum_eq_single (h.bud J.val),a.bud lib book eq,one_mul]
    · intro z _ ne
      by_cases nil : h.pathMark x z = 0
      · simp [nil]
      rw [vanished z nil ((a.term lib book nil).2.resolve_right fun q => ne q.1),mul_zero]
    simp
  next ne =>
    refine sum_eq_zero fun z _ => ?_
    by_cases nil : h.pathMark x z = 0
    · simp [nil]
    rw [vanished z nil ((a.term lib book nil).2.resolve_right fun q => ne q.2),mul_zero]

end Held

end GMP.Panels.FrozenChart.Bag
