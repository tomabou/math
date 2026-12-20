import LDMI.Graft

/-! Restrict a laminar family to a subfamily, deleting both coordinates
of every discarded label. In particular, a zero contribution can be dropped
from the cut metric without recomputing it. -/
open Finset
namespace LDMI
set_option linter.unusedSectionVars false
variable {V K W : Type*} [DecidableEq V]
  {f : Frame V} {d : Dual V W} {J S : Finset V} {b h i j : V}

def Dual.trim (d : Dual V W) (f : Frame V) (J : Finset V) : Dual V W :=
  {d with cuts := J, inside := fun h => d.inside h \ f.aux (d.cuts \ J)}

namespace Lam
variable (l : Lam f d) (sub : J ⊆ d.cuts)
include l sub

theorem disj_trim : Disjoint (f.aux (d.cuts \ J)) (f.core J) := by
  rw [l.ok.aux_sdiff l.bank (sub.trans l.bank)]
  have := l.ok.aux_real l.bank
  unfold Frame.core; grind

theorem core_trim : f.core J = f.core d.cuts \ f.aux (d.cuts \ J) := by
  rw [l.ok.aux_sdiff l.bank (sub.trans l.bank)]
  have := l.ok.aux_real l.bank
  have := f.aux_mono sub
  unfold Frame.core; grind

theorem live_trim (ss : S ⊆ f.req) :
    f.live J S = f.live d.cuts S \ f.aux (d.cuts \ J) := by
  have := (l.ok.aux_req ((sdiff_subset (t := J)).trans l.bank)).mono_right ss
  unfold Frame.live; rw [l.core_trim sub]; grind

theorem bag_trim (hh : h ∈ J) :
    (d.trim f J).bag h = d.bag h \ f.aux (d.cuts \ J) := by
  have nh := disjoint_right.mp (l.disj_trim sub)
    (mem_union_right f.real (f.aux_bud hh))
  unfold Dual.bag Dual.trim; dsimp; grind

theorem reals_trim (h : V) : (d.trim f J).reals f h = d.reals f h := by
  have := l.ok.aux_real (show d.cuts \ J ⊆ f.bank from sdiff_subset.trans l.bank)
  unfold Dual.reals Dual.trim; dsimp; grind

theorem trim : Lam f (d.trim f J) := by
  refine ⟨l.ok,sub.trans l.bank,?_,?_,?_,?_,?_⟩
  · intro h hh e
    exact l.out h (sub hh) (mem_sdiff.mp e).1
  · intro h hh
    rw [l.bag_trim sub hh]
    exact (l.paired _ (sub hh)).sdiff (l.ok.aux_paired (sdiff_subset.trans l.bank))
  · intro h hh
    rw [l.bag_trim sub hh]
    change _ ⊆ f.core J
    rw [l.core_trim sub]
    exact sdiff_subset_sdiff (l.sub _ (sub hh)) (Subset.refl _)
  · intro h hh
    rw [l.reals_trim sub]
    exact l.hit h (sub hh)
  · intro h hh k hk ne
    rw [l.bag_trim sub hh,l.bag_trim sub hk]
    rcases l.nest h (sub hh) k (sub hk) ne with e|e|e
    · exact .inl (sdiff_subset_sdiff e (Subset.refl _))
    · exact .inr (.inl (sdiff_subset_sdiff e (Subset.refl _)))
    · exact .inr (.inr (e.mono sdiff_subset sdiff_subset))

end Lam

variable [Field W]

theorem Dual.trim_dist (sub : J ⊆ d.cuts) (zero : ∀ k ∈ d.cuts, k ∉ J → d.q k = 0)
    (hi : i ∉ f.aux (d.cuts \ J)) (hj : j ∉ f.aux (d.cuts \ J)) :
    (d.trim f J).distance i j = d.distance i j := by
  unfold Dual.distance
  simp only [trim,mem_sdiff,hi,hj,not_false_eq_true,and_true]
  apply sum_subset sub
  intro k hk nk
  simp [zero k hk nk]

@[simp] theorem Frame.aux_singleton (f : Frame V) (b : V) :
    f.aux {b} = {b,f.mate b} := by simp [Frame.aux]

@[simp] theorem Dual.sub_erase (hb : b ∈ d.cuts) :
    d.cuts \ (d.cuts.erase b) = {b} := by grind

theorem Lam.erase_inside (_l : Lam f d) (hb : b ∈ d.cuts) (h : V) :
    (d.trim f (d.cuts.erase b)).inside h = d.inside h \ {b,f.mate b} := by
  simp [Dual.trim, Dual.sub_erase hb]

theorem Lam.erase_unchanged (l : Lam f d) (hb : b ∈ d.cuts) (hh : h ∈ d.cuts)
    (ne : b ≠ h) (n : b ∉ d.inside h) :
    (d.trim f (d.cuts.erase b)).inside h = d.inside h := by
  rw [l.erase_inside hb]
  have := (l.tip_iff hh hb).not.mpr (not_or.mpr ⟨ne,n⟩)
  grind

theorem Lam.erase_below (l : Lam f d) (hb : b ∈ d.cuts) (hh : h ∈ d.cuts)
    (ne : b ≠ h) (n : b ∉ d.inside h) :
    (d.trim f (d.cuts.erase b)).below h = d.below h := by
  unfold Dual.below
  rw [l.erase_unchanged hb hh ne n]
  change d.cuts.erase b ∩ _ = _
  grind

end LDMI
