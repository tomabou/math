import GMP.Mutual.Equations

/-!
# Exterior neighbors of the tested rows

Only the tip rows are protected. This suffices even for the
mixed term because the difference column has no auxiliary
coordinates.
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

open Face.Stair

variable {J K : h.Peak} {p : h.Loose} {g : h.Group}
  {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug}
  {A L X Y : SignalSpace n m} {d : ℕ}

namespace Bag

variable {h} (B : h.Bag)

def LowRows (J : h.Peak) (f : ℕ) (L : SignalSpace n m) :=
  ∀ x ∈ h.zone J.val B.proposal, h.level x < f ∨ h.isTip x → L x = 0

def HighOff (_B : h.Bag) (J : h.Peak) (f : ℕ) (C : SignalSpace n m) :=
  ∀ x, x ∉ h.members J.val → 2*k+1 < f + h.level x → ¬h.isTip x → C x = 0

theorem cross_grade (mx : x ∈ h.members J.val) (off : y ∉ h.members J.val)
    (hit : Pf.contact t x y ≠ 0) : 2*k+1 ≤ h.level x + h.level y :=
  h.across_level hit fun _ hi a =>
    (h.common_top hi (h.peak J) a mx).symm ▸ off

theorem cross_above (mx : x ∈ h.members J.val) (off : y ∉ h.members J.val)
    (hit : Pf.contact t x y ≠ 0) (high : h.base J.val < f)
    (test : h.level x < f ∨ h.isTip x) : 2*k+1 < f + h.level y ∧ ¬ h.isTip y := by
  have adj := Physical.bit_ne.mp hit
  have keep := (h.peak J).1
  constructor
  · rcases test with lt|tip
    · exact (cross_grade mx off hit).trans_lt (Nat.add_lt_add_right lt _)
    rw [(h.outside_tip keep mx off adj tip).2,h.bud_level (h.peak J)]
    omega
  rintro ⟨e,me,rfl⟩
  exact off (h.guarded.closed _ me _ (h.frame.date.member keep.1) _ mx adj.symm)

theorem restrict_test (r : B.Reply L C)
    (high : h.base J.val < f) (small : B.LowRows J f L) (far : B.HighOff J f C)
    (mx : x ∈ h.zone J.val B.proposal) (test : h.level x < f ∨ h.isTip x) :
    face t (h.limitTo J.val C) x = 0 := by
  have pair := mem_inter.mp ((B.zone_W J) ▸ mx : x ∈ h.members J.val ∩ B.W)
  rw [← small x mx test,← r.image _ pair.2]
  apply sum_congr rfl
  intro y _
  by_cases inside : y ∈ h.members J.val
  · rw [limitTo,ite_eq_left inside]
  rw [limitTo,ite_eq_right inside,mul_zero]
  by_cases off : Pf.contact t x y = 0
  · rw [off,zero_mul]
  obtain ⟨gt,nt⟩ := cross_above pair.1 inside off high test
  rw [far y inside gt nt,mul_zero]

theorem local_reply (r : B.Reply L C)
    (high : h.base J.val < f) (small : B.LowRows J f L) (far : B.HighOff J f C) :
    h.Legal J.val B.proposal f (h.limitTo J.val C) := by
  have area := B.local_surface r.here J
  refine ⟨area,h.kill_inside (h.peak J).1.1 area ?_,?_⟩
  · exact fun _ mx tip => B.restrict_test r high small far mx (.inr tip)
  exact fun _ mx nz => le_of_not_gt (fun lt => nz (B.restrict_test r high small far mx (.inl lt)))

end Bag
end GMP.Panels.FrozenChart
