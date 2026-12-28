import GMP.Panels.FrozenArm
import UMP.HICensus
import UMP.HIDryBalance
import UMP.HIReducedTipWalls

/-!
# Complete auxiliary pairs in a frozen chart

One signed weight per reserve slot is enough to prove the paired
property of every stored path, in either orientation of that slot.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {e f : Node n m × Node n m}

include h

theorem walls : TipWalls t := by
  obtain ⟨_,tr⟩ := h.ok.1.2.2.2
  exact TipWalls.trace (Reverse.setup_bank (Nat.le_add_right _ _)) tr

theorem tips : TipPaths t := by
  obtain ⟨_,tr⟩ := h.ok.1.2.2.2
  exact TipPaths.trace (Reverse.setup_bank (Nat.le_add_right _ _)) tr

theorem census (hi : i < h.family.size) (mx : x ∈ h.members i) :
    (∃ p, ∃ b, x = .inl (p,b)) ∨ OnDummy t x := by
  obtain ⟨_,tr⟩ := h.ok.1.2.2.2
  have data := (Reverse.setup_bank (Nat.le_add_right _ _)).census tr
  have cut := h.frame.date.member hi
  have known : t.known x = true := by
    by_contra bad
    have no := Bool.eq_false_iff.mpr bad
    have root := data.1 _ (h.frame.date.covered _ cut x mx) no
    exact h.stamps.outside _ cut x (List.mem_toFinset.mpr root) mx
  rcases data.2 _ known with real|d
  · rcases x with ⟨p,b⟩|x
    · exact .inl ⟨p,b,rfl⟩
    · cases real
  exact .inr d

theorem no_tip_bud (me : e ∈ t.dummy) (mf : f ∈ t.dummy) : e.1 ≠ f.2 := by
  intro eq
  have adj := h.walls.own _ mf
  rw [← eq] at adj
  exact h.walls.separate _ mf _ me adj

theorem no_real_dummy {p : Fin m} {b} : ¬OnDummy t (.inl (p,b)) := by
  rintro ⟨e,me,eq⟩
  obtain ⟨j,c,rfl⟩ := h.dummy me
  simp at eq

theorem path_aux (lab : t.labeled x = true) (me : e ∈ t.dummy) :
    e.1 ∈ t.path x ↔ e.2 ∈ t.path x := by
  obtain ⟨j,c,rfl⟩ := h.dummy me
  let w := fun v : Node n m =>
    (if v = .inr (.inr (j,c)) then (1:ℤ) else 0) -
    (if v = .inr (.inr (j,!c)) then 1 else 0)
  have cancel : t.Cancels w := by
    intro f mf
    obtain ⟨l,b,rfl⟩ := h.dummy mf
    cases b <;> cases c <;> by_cases eq : l = j <;> simp [w,eq]
  have real : ∀ v, (config G.matrix s).real v = true → w v = 0 := by
    rintro (p|p) lab
    · simp [w]
    · cases lab
  have root : ∀ v ∈ (config G.matrix s).roots, w v = 0 := by
    intro v mv
    simp only [config,Reverse.setup,List.mem_map] at mv
    obtain ⟨a,_,rfl⟩ := mv
    simp [w]
  obtain ⟨_,tr⟩ := h.ok.1.2.2.2
  have bal := aux_trace (Reverse.setup_bank (Nat.le_add_right _ _)) real root tr cancel x lab
  rw [← List.sum_toFinset _ (h.ok.2.2.1.simple _ lab)] at bal
  simp only [Config.price,ite_self,w,sum_sub_distrib,sum_ite_eq',List.mem_toFinset] at bal
  dsimp
  split_ifs at bal with m1 m2 m2 <;> simp only [List.mem_toFinset] at m1 m2 <;> simp [m1,m2] <;> omega

end GMP.Panels.FrozenChart
