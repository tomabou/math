import NR15.Root.HallLight

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] {P V R H E D Q W : Finset ℕ} {A B C : Columns F}
    {a b c d x y : Col F} {i j k : ℕ} {m : ℕ → ℕ}

variable (g : Light R V A H)
include g

theorem Light.active (t : Triangle R V A) (s : P ⊆ R) (p : Pair V A a b P) :
    P ⊆ H := by
  by_contra n
  obtain ⟨j,m,w⟩ := exists_min_image (P \ H) id (sdiff_nonempty.mpr n)
  obtain ⟨u,z⟩ := mem_sdiff.mp m
  have v : j ∈ V := by_contra fun q => z (g.base (mem_sdiff.mpr ⟨s u,q⟩))
  have r : Vanish P (A j) := by
    intro i h
    by_cases y : i ∈ H
    · exact g.quiet _ v z _ y
    exact t _ v _ (s h) (w i (mem_sdiff.mpr ⟨h,y⟩))
  obtain ⟨x,h,_⟩ := p.interpolate (fun _ => 1) 0 0
  exact zero_ne_one ((r.right x).symm.trans (h _ (mem_inter.mpr ⟨u,v⟩)))

theorem Light.equivalent (t : Triangle R V A) :
    (∃ P ⊆ R, Pair V A a b P) ↔ ∃ P ⊆ H, Pair (V ∩ H) A a b P := by
  constructor
  · rintro ⟨P,s,p⟩
    exact ⟨P,g.active t s p,(select_pair (g.active t s p)).mpr p⟩
  rintro ⟨P,s,p⟩
  exact ⟨P,s.trans g.sub,(select_pair s).mp p⟩

theorem Light.best (t : Triangle R V A) :
    Best R (Pair V A a b) P ↔ Best H (Pair (V ∩ H) A a b) P := by
  constructor
  · intro w
    have z := g.active t w.sub w.ok
    exact ⟨z,(select_pair z).mpr w.ok,fun _ s b => w.top _ (s.trans g.sub) ((select_pair s).mp b)⟩
  intro w
  exact ⟨w.sub.trans g.sub,(select_pair w.sub).mp w.ok,fun _ s b =>
    w.top _ (g.active t s b) ((select_pair (g.active t s b)).mpr b)⟩

theorem Light.opened (t : Triangle R V A) (r : DP.Ordered R V) :
    Open H (V ∩ H) A :=
  ⟨inter_subset_right,fun _ m _ n => t _ (mem_inter.mp m).1 _ (g.sub n),g.lit,fun i m h j n =>
    r _ (g.sub m) (fun y => h (mem_inter.mpr ⟨y,m⟩)) _ (mem_inter.mp n).1⟩

end NR15.Root.Hall
