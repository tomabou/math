import FastLDMI.Blocking.Pipe.Tier.Three

/-! Locks selected in another block can create at most two boundary defects on one recovered packet. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section


variable {K V : Type} [Field K] [DecidableEq V] [Fintype V]
  {A B C D E : Matrix V V K} {W X Y Q S T H : Finset V} {i j u v : V}

open Arms.Restore
namespace Defect
variable {s : Latch V} {g : V → V} {b : Site V K} {f y : V → K}
  {c d e : K} {k : V} {z : Finset V → ℕ} {M : ℕ}

theorem few (a : ∀ i ∈ H, Blank A Y i) (m : Used g A b Y) :
    H.card ≤ 2 := by
  obtain ⟨r,l⟩ := m.test
  by_contra! n
  obtain ⟨i,j,k,u,v,w,h,e,d⟩ := two_lt_card_iff.mp n

  let f := b.normal
  have t : ∀ (p q z : K), f i*p + f j*q + f k*z = 0 →
      r i*p + r j*q + r k*z = 0 → p=0 ∧ q=0 ∧ z=0 :=
    fun _ _ _ => three (a _ u) (a _ v) (a _ w) h e d (tested l)
  let c (y z : V) := f y*r z - f z*r y
  have q := (t (c j k) (c k i) (c i j) (by unfold c;ring) (by unfold c;ring)).2.2
  have g := (t (f j) (-f i) 0 (by ring) (by unfold c at q;linear_combination -q)).2.1
  have p := (t (r j) (-r i) 0 (by unfold c at q;linear_combination q) (by ring)).2.1
  exact one_ne_zero (t 1 0 0 (by simp [neg_eq_zero.mp g]) (by simp [neg_eq_zero.mp p])).1

def orphan (s : Latch V) (Q Y : Finset V) := (s.links Q ∩ Y) \ s.links Y

theorem orphan_count (p : s.Sound A W) (a : Alt A) (v : Q ⊆ W) (x : Y ⊆ Q)
    (m : Used g A b Y) : (orphan s Q Y).card ≤ 2 := by
  apply few _ m
  intro i h
  obtain ⟨u,d⟩ := mem_sdiff.mp h
  obtain ⟨r,t⟩ := mem_inter.mp u
  obtain ⟨w,c,n⟩ := s.mem_links.mp r
  refine ⟨t,fun j e => ?_⟩
  have g : j ≠ s.arm i := fun z => d (s.mem_links.mpr ⟨t,c,z ▸ e⟩)
  rw [a.skew,p.unit i (v w) c (v n) j (v (x e)),if_neg g,neg_zero]

end Defect

end
end FastLDMI.Blocking.Tree.Tier
