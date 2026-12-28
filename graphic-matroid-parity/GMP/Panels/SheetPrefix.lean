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

open UMP.Shell.Chain

namespace Sheet

variable {h} {I R I' R' : Type} [Fintype I] [Fintype I'] {p : h.Sheet I R} {q : h.Sheet I' R'}

variable [DecidableEq I] [Fintype R] [DecidableEq R]

theorem Regular.previous (reg : p.Regular h.plate) {i : I} (gt : 1 < (p.slot i).step) :
    ∃ j, (p.slot j).group = (p.slot i).group ∧ (p.slot j).step+1 = (p.slot i).step := by
  obtain ⟨a,nz⟩ := reg.row (.inl i)
  rcases a with j|(j|z)
  · obtain ⟨_,eq⟩ := h.input_link gt nz
    cases eq
  · exact ⟨j,h.link_out gt nz⟩
  obtain ⟨_,eq⟩ := h.input_link gt nz
  cases eq

theorem Regular.prefix (reg : p.Regular h.plate) :
    Prefix (fun i => (p.slot i).group) (fun i => (p.slot i).step-1) := by
  refine ⟨?_,?_⟩
  · intro i j eq
    obtain ⟨group,level⟩ := Prod.mk.inj eq
    dsimp only at level
    exact reg.occupied group (by have := (p.slot i).live.2.1; have := (p.slot j).live.2.1; omega)
  intro i late
  dsimp only at late
  obtain ⟨j,g,e⟩ := reg.previous (i := i) (by omega)
  exact ⟨j,g,by dsimp only; have := (p.slot j).live.2.1; omega⟩

theorem Regular.exists_slot (reg : p.Regular h.plate) {g : h.Group}
    (pos : 0 < j) (bound : j ≤ p.height g) :
    ∃ i, (p.slot i).group = g ∧ (p.slot i).step = j := by
  obtain ⟨i,rfl,e⟩ := p.tallest (pos.trans_le bound)
  by_cases eq : j = (p.slot i).step
  · exact ⟨i,rfl,eq.symm⟩
  obtain ⟨u,s,t⟩ := Prefix.earlier _ _ reg.prefix i (j-1) (by omega)
  exact ⟨u,s,by have := (p.slot u).live.2.1; omega⟩

omit [DecidableEq I] [Fintype R] [DecidableEq R] in
def place (p : h.Sheet I R) (i : I) : Slots p.height :=
  ⟨(p.slot i).group,⟨(p.slot i).step-1,
    by have := p.height_at i; have := (p.slot i).live.2.1; omega⟩⟩

theorem Regular.place_bij (reg : p.Regular h.plate) : Function.Bijective p.place := by
  constructor
  · intro i j e
    apply reg.prefix.1
    exact congrArg (fun z : Slots p.height => (z.1,z.2.val)) e
  rintro ⟨g,j,hj⟩
  obtain ⟨i,rfl,e⟩ := reg.exists_slot (j := j+1) (Nat.succ_pos _) hj
  refine ⟨i,Sigma.ext rfl (heq_of_eq (Fin.ext ?_))⟩
  exact show (p.slot i).step-1 = j by omega

end Sheet
end GMP.Panels.FrozenChart
