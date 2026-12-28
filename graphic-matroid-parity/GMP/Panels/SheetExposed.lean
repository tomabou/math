import GMP.Panels.SheetHeight
import GMP.Panels.SheetPrivate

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

theorem must_follow (e : h.Plug) (g : h.Group) (j : ℕ)
    (nz : h.plate (some e) (h.outlet g j 0) ≠ 0) : h.future e = true := by
  by_contra now
  rw [plate,Matrix.of_apply,h.on_now e now,map_zero,ite_self] at nz
  contradiction

namespace Sheet

variable {h} {I R : Type} [Fintype I] {p : h.Sheet I R}

omit [Fintype I] in
theorem next_link {i : I} {g : h.Group} {j : ℕ} (pos : 0 < j)
    (nz : h.plate (p.frame (.inl i)) (h.outlet g j 0) ≠ 0) :
    (p.slot i).group = g ∧ (p.slot i).step = j+1 := by
  have next : (p.slot i).step-1 ≠ 0 :=
    of_decide_eq_true (h.must_follow _ _ _ nz)
  obtain ⟨C,eq⟩ := h.input_link (g := (p.slot i).group)
    (j := (p.slot i).step) (by omega) nz
  simp only [outlet,Option.some.injEq,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at eq
  exact ⟨eq.1.symm,by omega⟩

omit [Fintype I] in
theorem zero_lookup {g : h.Group} {j : ℕ} (pos : 0 < j)
    {u : UMP.Shell.Chain.V I R}
    (nz : h.plate (p.frame u) (h.outlet g j 0) ≠ 0) :
    ∃ i, u = .inl i ∧ (p.slot i).group = g ∧ (p.slot i).step = j+1 := by
  rcases u with i|(i|s)
  · exact ⟨i,rfl,next_link pos nz⟩
  · have z := h.must_follow _ _ _ nz
    cases z
  have z := h.must_follow _ _ _ nz
  cases z

theorem empty_above {g : h.Group} {j : ℕ} (pos : 0 < j)
    (high : p.height g ≤ j) (i : UMP.Shell.Chain.V I R) :
    h.plate (p.frame i) (h.outlet g j 0) = 0 := by
  by_contra nz
  obtain ⟨i,_,a,b⟩ := zero_lookup pos nz
  have key := p.height_at i
  rw [a] at key
  omega

variable [DecidableEq I] [Fintype R] [DecidableEq R]

theorem Regular.exposed (reg : p.Regular h.plate) {i : I}
    (last : (p.slot i).step = p.height (p.slot i).group) :
    (p.slot i).signal ≠ 0 := by
  intro zero
  obtain ⟨u,nz⟩ := reg.row (.inr (.inl i))
  rw [h.swap_contact,frame,Draft.output,zero,empty_above (p.slot i).live.2.1 last.symm.le] at nz
  contradiction

end Sheet
end GMP.Panels.FrozenChart
