import Rank2.Internal.ResidualBound

/-! Exact scalar decision from prime decision and the three purely
mathematical exposure facts. No numerical exposure routine is
invoked by this decision algorithm. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Docket
open Polynomial

variable {s ε : ℝ} {need : Bool}

theorem speed (ht : Theory) (hs : 2 ≤ s) (hp : PrimeSpeed need s)
    (hr : IrregularSpeed need s) : ResidualSpeed need s := by
  obtain ⟨b,B,P,hB,hp⟩ := hp
  obtain ⟨c,D,Q,hD,hr⟩ := hr
  obtain ⟨J,hJ⟩ := bits P Q
  let I := {a : ℕ × ℕ × ℕ // (a.2.1:ℝ) ≤ B*(width a.1:ℝ)^s ∧
    (a.2.2:ℝ) ≤ D*(width a.1:ℝ)^s}
  let M := fun a : I => a.val.1
  have hw : Growth M s (fun a => a.val.2.1) := ⟨B,hB,fun a => a.property.1⟩
  have hv : Growth M s (fun a => a.val.2.2) := ⟨D,hD,fun a => a.property.2⟩
  obtain ⟨E,hE,he⟩ := ((tiny_growth M).lift hs).add (large_growth hs hw hv)
  refine ⟨b+c+6,E,J,hE,?_⟩
  intro d m hd
  rw [Nat.add_mul,Nat.add_mul] at hd
  have hx : 0 < width m ^ 2 := pow_pos (by unfold width; omega) _
  have hd' : 6 ≤ d := by omega
  by_cases hm : 5 ≤ m
  · obtain ⟨q,w,hq,hw⟩ := hp d m hm (by omega)
    obtain ⟨r,t,hr,ht'⟩ := hr d m hm (by omega)
    exact ⟨_,_,large_ok ht hm hd' hq hr (fun h => (le_max_right ..).trans (hJ h d m)),
      le_trans (Nat.cast_le.mpr (Nat.le_add_left ..)) (he ⟨(m,w,t),hw,ht'⟩)⟩
  by_cases hn : 0 < m
  · have hs' := he ⟨(m,0,0),by simp; constructor <;> positivity⟩
    refine ⟨tiny hd' ⟨0,hn⟩,tinyW m,?_,le_trans (Nat.cast_le.mpr (Nat.le_add_right ..)) hs'⟩
    intro K _ _ g h z a C b hi _ _
    exact (tiny_ok hi _ hd' (by omega)).weaken le_rfl ((le_max_left ..).trans (hJ h d m))
  refine ⟨noWitness m,0,?_,by simp; positivity⟩
  intro K _ _ g h z a C b hi hm'
  exact (hn hm').elim

theorem irregular (hs : 1 ≤ s) : IrregularSpeed false s := by
  obtain ⟨D,hD,hd⟩ := ((((Growth.one (id : ℕ → ℕ)).right 3).pre (by norm_num) 1).lift hs)
  refine ⟨0,D,C 2,hD,?_⟩
  intro d m _ _
  refine ⟨yes m,1+m*3,?_,hd m⟩
  intro K _ _ g h z a C b _ _ _ hn
  rw [eval_C]
  exact yes_ok g _ hn

theorem decision (ht : Theory) (hε : 0 < ε) (hp : PrimeSpeed false (9/4+ε)) :
    Decision.Speed ε :=
  (speed ht (by linarith) hp (irregular (by linarith))).decision hε

theorem witness (ht : Theory) (hε : 0 < ε) (hp : PrimeSpeed true (5/2+ε))
    (hr : IrregularSpeed true (5/2+ε)) : Internal.Speed ε :=
  (speed ht (by linarith) hp hr).speed hε

end Rank2.Internal.Cut.Docket
