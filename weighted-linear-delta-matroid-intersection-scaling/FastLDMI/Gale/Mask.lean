import FastLDMI.Gale.Cut

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}


variable {C : Matrix V V K}

omit [DecidableEq V] in
theorem sees.congr (w : sees h B s f g) (m : ∀ i ∈ s, ∀ j ∈ s, B i j = C i j)
    (e : ∀ i ∈ s, f i = a i ∧ g i = b i) : sees h C s a b := by
  obtain ⟨t,l,n,k⟩ := w
  exact ⟨_,l,n,kernel_congr k (fun _ x _ y => m _ (l x) _ (l y))
    (fun _ x => e _ (l x))⟩

structure Pad (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K)
    (C : Matrix V V K) (a : V → K) : Prop where
  base : Calm h B s
  alt : Alt C
  within : ∀ i ∈ s, ∀ j ∈ s, C i j = B i j
  away : ∀ i ∉ s, ∀ j, C i j = 0
  normal : ∀ i ∈ s, a i = f i
  ext : Supp s a
  paired : ∀ i ∉ s, ∃ j, h j = h i ∧ j ≠ i

namespace Pad
variable (w : Pad h B s f C a)
include w

theorem calm : Calm h C univ := by
  refine ⟨w.base.fix,w.alt,fun _ _ _ _ => mem_univ _,?_⟩
  intro t _ m e
  have n : t ⊆ s := by
    intro i l
    obtain ⟨j,_,z⟩ := e.row w.alt l
    exact by_contra fun u => z (w.away i u j)
  exact w.base.none _ n m (e.congr (fun _ k _ l => (w.within _ (n k) _ (n l)).symm))

theorem exact (r : V → K) : sees h C univ a r ↔ sees h B s f r := by
  have q : Whole h sᶜ := fun i m j l => mem_compl.mpr
    (fun u => mem_compl.mp m (w.base.whole _ u _ l.symm))
  have c : Cross C s sᶜ 0 0 := ⟨disjoint_compl_right,fun i _ j n =>
    by rw [w.alt.skew,w.away j (mem_compl.mp n),neg_zero];simp⟩
  constructor
  · intro z
    have e := separate c (w.calm.restrict (subset_univ _) w.base.whole)
      (w.calm.restrict (subset_univ _) q) (f := a) (g := r) (by simpa)
    rcases e with t|t|⟨t,_⟩|⟨t,_⟩
    · exact t.congr w.within (fun _ n => ⟨w.normal _ n,rfl⟩)
    · exact (t.nonzero (fun _ n => w.ext _ (mem_compl.mp n))).elim
    · exact (t.nonzero (fun _ _ => rfl)).elim
    exact (t.nonzero (fun _ _ => rfl)).elim
  intro t
  exact (t.congr (fun _ m _ n => (w.within _ m _ n).symm)
    (fun _ n => ⟨(w.normal _ n).symm,rfl⟩)).mono (subset_univ _)

end Pad


end
end FastLDMI.Gale
