import GMP.Panels.TrialRoad
import GMP.Panels.ForcedVisible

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

open UMP.Shell.Chain Subdivision

namespace Sheet

variable {h} {I R : Type} (p : h.Sheet I R) {B : h.Bag} {ε : Bool}

variable [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]

theorem predecessor (reg : (p.test B).det ≠ 0) (i : I)
    (late : B.count (p.slot i).group + 1 < (p.slot i).step) :
    ∃ j, (p.slot j).group = (p.slot i).group ∧ (p.slot j).step+1 = (p.slot i).step := by
  obtain ⟨u,nz⟩ := Residue.incident (A := B.table) (u := p.trial) reg (.inl i)
  change B.table (h.inlet (p.slot i).group (p.slot i).step) _ ≠ 0 at nz
  rw [B.private_contact late] at nz
  obtain ⟨C,eq⟩ := h.input_link (by omega) nz
  rcases u with j|(j|z)
  · cases eq
  · change (p.slot j).exitName = _ at eq
    simp only [Draft.exitName,outlet,Option.some.injEq,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at eq
    have := (p.slot j).live.2.1
    exact ⟨j,eq.1,by omega⟩
  cases eq

def hits (S : Finset I) (g : h.Group) := ∃ i ∈ S, (p.slot i).group = g

structure Extension (B : h.Bag) (ε : Bool) : Prop where
  reg : (p.test B).det ≠ 0
  higher : ∀ i, B.count (p.slot i).group < (p.slot i).step
  enabled : ∀ i, (p.slot i).group ∉ B.closed ε → B.usable ε (p.slot i)
  fresh : ∀ z, (p.origin z).val ∈ B.free

variable {p} {S T : Finset I} {W U : Finset R}

namespace Extension

variable (f : p.Extension B ε)
include f

theorem first (minor : Minor (p.test B) S W) (hit : p.hits S g) :
    ∃ i ∈ S, (p.slot i).group = g ∧ (p.slot i).step = B.count g+1 := by
  let A := S.filter fun i => (p.slot i).group = g
  have some : A.Nonempty := by
    obtain ⟨i,s,e⟩ := hit
    exact ⟨i,mem_filter.mpr ⟨s,e⟩⟩
  obtain ⟨i,mem,least⟩ := Finset.exists_min_image A (fun i => (p.slot i).step) some
  obtain ⟨inside,e⟩ := mem_filter.mp mem
  refine ⟨i,inside,e,?_⟩
  have lower := f.higher i
  rw [← e]
  by_contra gap
  have late : B.count (p.slot i).group + 1 < (p.slot i).step := by omega
  obtain ⟨j,group,step⟩ := (p.partOf S W).predecessor (p.road minor).reg ⟨i,inside⟩ late
  have y := least j.val (mem_filter.mpr ⟨j.property,group.trans e⟩)
  change (p.slot j.val).step + 1 = (p.slot i).step at step
  exact Nat.not_succ_le_self _ (step.trans_le y)

theorem together (m : Minor (p.test B) S W) (n : Minor (p.test B) T U)
    (hit : p.hits S g) (hit' : p.hits T g) : ¬Disjoint S T := by
  obtain ⟨i,mi,gi,li⟩ := f.first m hit
  obtain ⟨j,mj,gj,lj⟩ := f.first n hit'
  have eq : p.trial (.inl i) = p.trial (.inl j) := by
    rw [trial,trial,Draft.input,Draft.input,gi,gj,li,lj]
  obtain rfl := inl.inj ((Residue.unique (A := B.table) (u := p.trial) f.reg) eq)
  exact fun dis => Finset.disjoint_left.mp dis mi mj

end Extension

end Sheet
end GMP.Panels.FrozenChart

