import GMP.Local.Access

/-!
# Level slices of the direct positions

All neighbors of a direct tip in the shell pass the same level
test. A tip strictly further inside could only see a split bud,
where the signal vanishes.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

noncomputable def plain (i : ℕ) (keep : ℕ → Prop) (C : SignalSpace n m) (x : Node n m) :=
  if h.exposedHere i x ∧ keep (h.level x) then C x else 0

variable {P : ℕ → Prop}

theorem plain_here (nz : h.plain i P C x ≠ 0) :
    (h.exposedHere i x ∧ P (h.level x)) ∧ C x ≠ 0 := by
  simpa [plain,and_assoc] using nz

theorem plain_inside (v : h.InsideSignal i Q C) (P : ℕ → Prop) :
    h.InsideSignal i Q (h.plain i P C) := fun _ nz => v _ (h.plain_here nz).2

theorem plain_killed (w : h.Witness i Q) (high : h.target i Q < f)
    (v : h.Legal i Q f C) (low : h.LowAt i f C) (P : ℕ → Prop) :
    h.Killed (h.plain i P C) := by
  intro e me
  by_contra nz
  obtain ⟨x,_,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨on,act⟩ := mul_ne_zero_iff.mp hit
  obtain ⟨⟨here,pass⟩,live⟩ := h.plain_here act
  have edge : Adj t.A e.1 x := of_not_not (fun no => on (Physical.zero no))
  have hi := w.keep
  have tip : h.exposedHere i e.1 := by
    refine ⟨h.guarded.closed e me _ (h.frame.date.member hi.1) x here.1 edge,?_⟩
    intro j mj tip
    have out := (h.outside_tip (h.mem_children.mp mj).1 tip (here.2 j mj) edge ⟨e,me,rfl⟩).2
    exact live (out ▸ h.no_bud hi mj v low (h.stay_below w mj high))
  apply nz
  rw [← v.killed e me]
  apply sum_congr rfl
  intro y _
  by_cases off : C y = 0
  · simp only [plain,off,ite_self]
  by_cases dy : Adj t.A e.1 y
  · have my := (mem_inter.mp (v.inside y off)).1
    have eq := h.complementary hi me tip my dy
    have direct : h.exposedHere i y :=
      ⟨my,fun j m a => tip.2 _ m (h.guarded.closed e me _
        (h.frame.date.member (h.mem_children.mp m).1.1) _ a dy)⟩
    have lev : h.level y = h.level x := Nat.add_left_cancel
      (eq.trans (h.complementary hi me tip here.1 edge).symm)
    rw [plain,ite_eq_left (And.intro direct (lev ▸ pass))]
  have z : Pf.contact t e.1 y = 0 := Physical.zero dy
  rw [z,zero_mul,zero_mul]

theorem plain_lower (run : Change.Lineage G.matrix s t h.code)
    (w : h.Witness i Q) (mz : z ∈ h.members i) (high : h.target i Q < h.level z)
    (v : h.Legal i Q (h.level z) C) (low : h.LowAt i (h.level z) C) :
    h.amount z (h.plain i (fun u => u + h.level z < h.day i) C) = 0 := by
  apply h.no_meeting run w.keep _ (h.plain_killed w high v low _)
  refine ⟨mz,fun y nz => ?_⟩
  obtain ⟨⟨direct,small⟩,_⟩ := h.plain_here nz
  exact ⟨⟨mz,direct.1,fun _ m _ => direct.2 _ m⟩,by omega⟩

end GMP.Panels.FrozenChart
