import GMP.Panels.TrialLayout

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

noncomputable def test (B : h.Bag) := B.table.submatrix p.trial p.trial

omit [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R] in
theorem grade (B : h.Bag) (i j : V I R) (nz : p.test B i j ≠ 0) :
    p.labels i + p.labels j = 2*k+1 :=
  B.reduced.grades _ _ nz

theorem divisible (reg : (p.test B).det ≠ 0) :
    Divisible (p.test B) Subdivision.mate (fun i => p.labels i % 2 = 0) :=
  Subdivision.divisible p.labels (fun _ _ => B.reduced.symmetric _ _) (p.grade B)
    p.graded.pair p.graded.root reg

def partOf (S : Finset I) (W : Finset R) : h.Sheet ↥S ↥W :=
  ⟨fun i => p.slot i.val,fun r => p.origin r.val⟩

omit [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R] in
theorem restrict_trial (S : Finset I) (W : Finset R) :
    p.trial ∘ narrow S W = (p.partOf S W).trial := by
  funext u
  rcases u with i|(i|r) <;> rfl

omit [Fintype I] [Fintype R] in
theorem road {S : Finset I} {W : Finset R} (m : Minor (p.test B) S W) :
    Road ((p.partOf S W).test B) (p.partOf S W).labels k := by
  refine ⟨(p.partOf S W).graded,(p.partOf S W).grade B,?_,(Fintype.card_coe _).trans m.two⟩
  have good := m.regular
  unfold test at good
  rw [Matrix.submatrix_submatrix,p.restrict_trial] at good
  exact good

omit [Fintype I] [Fintype R] in
theorem enter {S : Finset I} {W : Finset R} (m : Minor (p.test B) S W)
    (on : (p.partOf S W).Enabled B ε) :
    ∃ q : (B.view ε).virtual.Path (k+1), h.central (q.pair (k+1)).1 (q.pair (k+1)).2 :=
  by
    obtain ⟨q,top⟩ := (p.road m).path ((p.partOf S W).lift on)
    refine ⟨q,top.resolve_right ?_⟩
    intro other
    have eq : h.rank (q.pair (k+1)).1 = k+1 := (q.level (k+1) le_rfl).1
    exact (Nat.not_succ_le_self k) (eq.ge.trans other.1.1)

end Sheet
end GMP.Panels.FrozenChart

