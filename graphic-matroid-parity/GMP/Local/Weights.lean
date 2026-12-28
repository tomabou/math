import GMP.Local.Bilinear

/-!
# The full and the projected cofactor in original coordinates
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

def InsideSignal (i : ℕ) (Q : UMP.Selection m) (C : SignalSpace n m) :=
  ∀ x, C x ≠ 0 → x ∈ h.zone i Q

theorem carrier_inside (v : h.InsideSignal i Q C) : h.Carrier C := by
  intro x nz
  rcases h.surface_iff.mp (mem_inter.mp (v _ nz)).2 with ⟨p,_,b,rfl⟩|m
  · exact .inl trivial
  exact .inr m

theorem kill_inside (hi : i < h.family.size) (v : h.InsideSignal i Q C)
    (kill : ∀ x ∈ h.zone i Q, h.isTip x → face t C x = 0) : h.Killed C := by
  intro e me
  by_cases tip : e.1 ∈ h.members i
  · exact kill _ ((h.zone_dummy ⟨_,me,.inl rfl⟩).mpr tip) ⟨_,me,rfl⟩
  apply sum_eq_zero
  intro x _
  by_cases off : C x = 0
  · exact mul_eq_zero_of_right _ off
  apply mul_eq_zero_of_left
  apply Physical.zero
  intro edge
  exact tip (h.guarded.closed e me _ (h.frame.date.member hi) x (mem_inter.mp (v x off)).1 edge)

theorem weight_inside (i : ℕ) (Q : UMP.Selection m) :
    h.InsideSignal i Q (h.weight i Q) :=
  fun _ nz => (Pf.exposed nz).1

theorem carrier_weight (i : ℕ) (Q : UMP.Selection m) : h.Carrier (h.weight i Q) :=
  h.carrier_inside (h.weight_inside i Q)

theorem kill_weight (hi : h.family.keep k i) (Q : UMP.Selection m) : h.Killed (h.weight i Q) :=
  h.kill_inside hi.1 (h.weight_inside i Q) (fun x m _ => h.null x m)

theorem original_weight (run : Change.Lineage G.matrix s t h.code)
    (hi : h.family.keep k i) (Q : UMP.Selection m) :
    h.coefficients (h.weight i Q) = h.majorPart (h.weight i Q) :=
  funext (h.concentrate run (h.carrier_weight _ _) (h.kill_weight hi Q))

theorem major_inside (hi : i < h.family.size) (v : h.InsideSignal i Q C) (nz : h.majorPart C x ≠ 0) :
    x ∈ h.original (Q ∩ h.pairs i) := by
  rw [majorPart] at nz
  split at nz
  next valid =>
    obtain ⟨here,surf⟩ := mem_inter.mp (v _ nz)
    rcases h.surface_iff.mp surf with ⟨p,mp,b,rfl⟩|d
    · rw [h.original_real,mem_inter]
      refine ⟨mp,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      cases b
      · exact here
      exact (h.whole hi _).mpr here
    exact (h.major_dummy d valid).elim
  contradiction

end GMP.Panels.FrozenChart
