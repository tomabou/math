import NR15.Loom.Light

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Loom

open NR53 NR53.Front NR15.Rake Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem ℕ}

def coherent (x : Front.Data F) (z : MapData F) :=
  ∀ i j, x.2.1 i = x.2.1 j → markAt z i = markAt z j

theorem aligned (y : Drive F) : coherent y.1.1 (rootMap y) := by
  intro i j t
  change (rootMap y).1.2.1 i = (rootMap y).1.2.1 j at t
  simp only [markAt,lookup,t]

def link (y : Drive F) (z : MapData F) (k : ℕ) :=
  let p := index (atlas y.1.1) k
  edgeLimit y z p.2 p.1

def beat (y : Drive F) (z : MapData F) :=
  min (leastTime y.2.2.1 y.1.1.1.1 (fun i => min (due y z i) (baseLimit y z i)))
    (leastTime y.2.2.1 (size (atlas y.1.1)) (link y z))

theorem timer (g : coherent y.1.1 z) (t : ℕ) : t ≤ beat y z ↔ t ≤ ticks y z := by
  rw [beat,le_min_iff,least_iff,least_iff,ticks_iff]
  constructor
  · rintro ⟨⟨u,b⟩,_,c⟩
    refine ⟨u,fun i p => ⟨(le_min_iff.mp (b i p)).1,(le_min_iff.mp (b i p)).2,?_⟩⟩
    intro j q
    let h := center y.1.1.1.1 y.1.1.2.1
    by_cases e : y.1.1.2.1 j ≠ h ∨ y.1.1.2.1 i ≠ h
    · obtain ⟨k,v,w⟩ := covered (show live y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 h j i from ⟨q,p,e⟩)
      change index (atlas y.1.1) k = (j,i) at w
      have d := c k v
      rw [link,w] at d
      exact d
    have b := not_or.mp e
    rw [edgeLimit,ite_eq_left (g i j ((not_not.mp b.2).trans (not_not.mp b.1).symm))]
    exact u
  rintro ⟨u,b⟩
  refine ⟨⟨u,fun i p => le_min (b i p).1 (b i p).2.1⟩,u,fun k p => ?_⟩
  have v := valid (show k < size (layout y.1.1.1.1 y.1.1.1.2 y.1.1.2.1
    (center y.1.1.1.1 y.1.1.2.1)) from p)
  exact (b _ v.2.1).2.2 _ v.1

theorem match_time (g : coherent y.1.1 z) : beat y z = ticks y z :=
  le_antisymm ((timer g _).mp le_rfl) ((timer g _).mpr le_rfl)


end NR15.Loom
