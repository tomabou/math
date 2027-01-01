import FastLDMI.Arms.Padded

/-! # Interpreting the padded survey in its original ambient coordinates -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar Scan

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s : Finset V} {X : I → Site V K} {D : Finset I}
    {f r u : V → K} {i : I} {j : V}

omit [Fintype V] [DecidableEq V] in
theorem Binary.mate (a : Binary h) (i : V) : ∃ j, h j = h i ∧ j ≠ i := by
  by_cases m : h i = i
  · obtain ⟨j,⟨n,e⟩,_⟩ := a.other i
    exact ⟨j,n,fun y => e (by rwa [y])⟩
  exact ⟨_,a.fix i,m⟩

omit [Fintype V] [DecidableEq V] in
theorem Site.off.change {x : Site V K} (m : x.pivot ∈ x.zone) (a : x.off r)
    (q : ∀ i ∈ x.zone, r i = u i) : x.off u :=
  fun i b => by rw [← q i b,← q _ m,a _ b]

namespace Survey
variable (c : Clean h B s) (w : Survey h (pad s B) univ (piece s f) X D)
include c w

theorem sub_of_pad (m : i ∈ D) : (X i).zone ⊆ s := by
  have a (j : V) (n : j ∈ (X i).zone) (e : j ∉ s) : j = (X i).pivot := by
    have y : (X i).off (Star.unitVec K j) := by
      by_contra l
      have v := (w.exact _).mpr ⟨i,m,l⟩
      exact c.unit_away e (c.pad_iff.mp v)
    by_contra z
    have d := y j n
    rw [Star.delta,Star.delta,if_pos rfl,if_neg z,zero_mul] at d
    exact one_ne_zero d
  intro j n
  by_contra bad
  obtain ⟨k,p,t⟩ := c.binary.mate j
  have r := a k ((w.active i m).whole j n k p) (fun l => bad (c.whole k l j p.symm))
  exact t (r.trans (a j n bad).symm)

theorem unpad : Survey h B s f X D := by
  have sub i (m : i ∈ D) := sub_of_pad c w m
  constructor
  · refine ⟨c,sub,?_,w.disjoint,?_⟩
    · intro i m
      have y := w.active i m
      exact ⟨y.whole,y.mem,y.one,fun _ k => hit_congr (y.power _ k)
        (fun _ e _ g => pad_in (sub i m e) (sub i m g)) (fun _ _ => ⟨rfl,rfl⟩)⟩
    intro i m j n g v e
    exact (w.orth i m j n g v e).change (w.active j n).mem
      (fun _ t => pad_mul (e.1.mono (sub i m)) (sub j n t))
  · intro i m
    exact (w.source i m).change (w.active i m).mem (fun _ n => if_pos (sub i m n))
  · intro j m k
    exact (if_pos m).symm.trans (w.off j (mem_univ _) k)
  · intro j m k i n v p
    exact (pad_mul (p.1.mono (sub i n)) m).symm.trans (w.vanish j (mem_univ _) k i n v p)
  intro r
  exact c.pad_iff.symm.trans (w.exact _)

end Survey

namespace ScanView
variable [DecidableEq K]

def padded (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K) : Data V K :=
  ⟨h,pad s B,piece s f⟩

theorem compute_part (d : Axis V) (c : Clean h B s) (f : V → K) :
    let x := padded h B s f
    ∃ R y t, Compute d x R y t ∧ t ≤ 42000*(Fintype.card V+1)^2 ∧
      y = R.label x ∧ Survey h B s f (site x R) (roots R) := by
  obtain ⟨R,y,t,w,p,l,z⟩ := compute d c.padded (piece s f)
  exact ⟨R,y,t,w,p,l,Survey.unpad c z⟩

end ScanView
end FastLDMI.Arms
