import GMP.Mutual.Exterior

/-!
# Extending the vanishing condition from a shell to the whole table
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

structure Discrepancy (J : h.Peak) (f : ℕ) (X : SignalSpace n m) : Prop where
  high : h.base J.val < f
  within : h.Within J.val B.proposal X
  vanish : ∀ E, h.Legal J.val B.proposal f E → X ⬝ᵥ h.majorPart E = 0

namespace Discrepancy

variable {B} (dX : B.Discrepancy J f X)
include dX

theorem local_mem (nz : X x ≠ 0) : x ∈ h.members J.val ∧ x ∈ B.U := by
  obtain ⟨mx,major⟩ := h.cluster_mem (h.peak J).1 (dX.within x nz)
  rw [B.zone_W,mem_inter,B.W_iff] at mx
  exact ⟨mx.1,mx.2.resolve_right (fun aux => h.major_dummy aux major)⟩

theorem test (r : B.Reply L C) (small : B.LowRows J f L) (far : B.HighOff J f C) :
    X ⬝ᵥ C = 0 := by
  refine Eq.trans ?_ (dX.vanish _ (B.local_reply r dX.high small far))
  apply sum_congr rfl
  intro x _
  by_cases off : X x = 0
  · rw [off,zero_mul,zero_mul]
  obtain ⟨mem,live⟩ := dX.local_mem off
  rw [majorPart,ite_eq_left (B.U_major live),limitTo,ite_eq_left mem]

theorem column (r : B.Reply L C) (grade : ∀ u, L u ≠ 0 → f ≤ h.level u)
    (clear : ∀ v, h.isTip v → L v = 0) : X ⬝ᵥ C = 0 := by
  apply dX.test r
  · intro v _ test
    rcases test with lt|tip
    · exact not_not.mp (fun on => lt.not_ge (grade _ on))
    exact clear _ tip
  intro v _ gt _
  exact not_not.mp (fun on => gt.not_ge (by rw [add_comm]; exact B.reply_limit r grade on))

theorem opposite (sol : B.Solves c₁ C) (tie : f + h.age c₁ = 2*k+1) : X ⬝ᵥ C = 0 := by
  apply dX.column (B.actual_reply sol)
  · intro u nz
    have a := B.load_level nz
    omega
  rintro _ ⟨e,me,rfl⟩
  exact B.killed_load _ me

theorem answer_off (r : B.Reply X C) (ge : f ≤ h.level x) (nt : ¬ h.isTip x) : C x = 0 := by
  obtain ⟨E,s⟩ := B.has_reply (atom x)
  have no : X ⬝ᵥ E = 0 := by
    apply dX.column s
    · intro u nz
      have eq : x = u := by simpa [atom] using nz
      exact eq ▸ ge
    exact fun v tip => ite_eq_right (fun eq : x = v => nt (eq ▸ tip))
  rw [← B.reciprocal r s,test_atom] at no
  exact no

theorem mixed (dY : B.Discrepancy K u Y) (diff : J ≠ K)
    (tie : f + u = 2*k+1) (s : B.Reply Y C) : X ⬝ᵥ C = 0 := by
  apply dX.test s
  · intro x mx _
    by_contra on
    have mem := (mem_inter.mp mx).1
    exact diff (Subtype.ext (h.common_top (h.peak _) (h.peak _) mem (dY.local_mem on).1))
  exact fun _ _ gt nt => dY.answer_off s (by omega) nt

end Discrepancy
end Bag
end GMP.Panels.FrozenChart
