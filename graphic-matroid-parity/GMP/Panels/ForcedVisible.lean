import GMP.Panels.ForcedShape
import GMP.Panels.SheetUnused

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

theorem high_of_contact {e : h.Badge} (level : h.rank e.row = i+1) (gt : 1 < j)
    (nz : h.plate (h.inlet (.inl J) j) (h.upperPort e) ≠ 0) :
    h.High J i e.row := by
  obtain ⟨d,read⟩ := h.unpack_draft (r := e.row) (by omega)
  obtain ⟨C,eq⟩ := h.input_link gt nz
  have high : ¬Scene.descends h e.row := by
    intro low
    rw [Scene.top_inlet read low] at eq
    cases eq
  rw [Scene.top_outlet read high] at eq
  have same := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj (Option.some.inj eq)))
  exact ⟨⟨d,read,same⟩,level,high⟩

theorem low_of_contact {e : h.Badge} (level : h.rank e.row = i+1) (gt : 1 < j)
    (nz : h.plate (h.inlet (.inl J) j) (h.lowerPort e) ≠ 0) :
    h.Low J i e.row := by
  obtain ⟨d,read⟩ := h.unpack_draft (r := e.row) (by omega)
  obtain ⟨C,eq⟩ := h.input_link gt nz
  have low : Scene.descends h e.row := by
    by_contra high
    rw [Scene.bottom_inlet read high] at eq
    cases eq
  rw [Scene.bottom_outlet read low] at eq
  have same := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj (Option.some.inj eq)))
  exact ⟨⟨d,read,same⟩,level,low⟩

namespace Bag

variable {h} (B : h.Bag) {ε : Bool}

theorem display {r w : Row n m} (nz : (B.view ε).virtual.A r w ≠ 0) :
    B.sense ε r ∧ B.sense ε w ∧ h.rank r = h.rank w+1 ∧
      B.table (h.upperPort (h.token r)) (h.lowerPort (h.token w)) ≠ 0 := by
  have ⟨a,b,c⟩ := (B.view ε).focus nz
  exact ⟨a,b,c,fun eq => nz ((ite_eq_left ⟨a,b,c⟩).trans eq)⟩

theorem private_contact (gap : B.count g + 1 < j) (x : h.Terminal) :
    B.table (h.inlet g j) x = h.plate (h.inlet g j) x := B.log.unchanged gap x

theorem high_up (gap : B.height J < i) (down : h.High J i w)
    (nz : (B.view ε).virtual.A r w ≠ 0) : h.High J (i+1) r := by
  obtain ⟨_,_,lev,hit⟩ := B.display nz
  rw [down.2.1] at lev
  obtain ⟨d,read,g,v⟩ := down.facts
  have cap := h.rank_bound r
  unfold height at gap
  have old : B.count (.inl J)+1 < d.step := by omega
  rw [B.reduced.symmetric,Scene.bottom_inlet (e := h.token w) read down.2.2,g,
    B.private_contact old] at hit
  exact h.high_of_contact (e := h.token r) lev (by omega : 1 < d.step) hit

theorem low_down (gap : B.height J < i) (up : h.Low J (i+1) r)
    (nz : (B.view ε).virtual.A r w ≠ 0) : h.Low J i w := by
  obtain ⟨_,_,lev,hit⟩ := B.display nz
  rw [up.2.1] at lev
  obtain ⟨d,read,g,v,_⟩ := up.facts
  unfold height at gap
  have old : B.count (.inl J)+1 < d.step := by omega
  rw [Scene.top_inlet (e := h.token r) read up.2.2,g,B.private_contact old] at hit
  exact h.low_of_contact (e := h.token w) (Nat.succ.inj lev.symm) (by omega : 1 < d.step) hit

end Bag
end GMP.Panels.FrozenChart

