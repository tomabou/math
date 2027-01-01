import FastLDMI.Arms.Restore.Safe


open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}

variable {I : Type} [DecidableEq I] {S F U : Finset V}
    {A : I → Site V K} {T M : Finset I} {i j : I} {l : V}

variable {P : Finset I} {N : Finset V} {R : I → Finset V}

variable {Z : I → Finset (Site V K)}
namespace Restart

variable (p : Restart h B C S D F U A T M P N R)
    (lost : Removed h B C D U A T M P N R Z)
include p


theorem small (m : i ∈ M) : R i ⊂ (A i).zone := by
  obtain ⟨_,_,_,_,r⟩ := p.loaded _ m
  refine ⟨fun _ v => (mem_sdiff.mp ((r _).mp v).1).1,?_⟩
  obtain ⟨l,k⟩ := (p.cut.used _ m).packet.nonempty
  obtain ⟨y,z⟩ := mem_inter.mp k
  exact fun e => (mem_sdiff.mp ((r l).mp (e y)).1).2 z

theorem residual (m : i ∈ M) : R i ⊆ S \ D := by
  obtain ⟨_,_,_,_,r⟩ := p.loaded _ m
  exact fun _ v => p.local_sub (p.cut.via m) ((r _).mp v).1

theorem clean_part (m : i ∈ M) : Clean h C (R i) := by
  obtain ⟨_,_,_,c,r⟩ := p.loaded _ m
  apply p.clean.restrict (p.residual m)
  intro l n j e
  obtain ⟨a,d⟩ := (r _).mp n
  exact (r _).mpr ⟨c.clean.whole _ a _ e,fun t v k =>
    d _ v ((c.active _ v).whole _ k _ e.symm)⟩

theorem sub : keep A P ∪ M.biUnion R ⊆ S \ D := by
  intro l m
  rcases mem_union.mp m with v|v
  · obtain ⟨i,q,z⟩ := mem_biUnion.mp v
    exact p.local_sub (mem_sdiff.mp (p.live q)).1 ((p.old_live q).untouched z)
  obtain ⟨i,q,z⟩ := mem_biUnion.mp v
  exact p.residual q z

include lost

theorem independent (m : i ∈ M) (n : j ∈ M) (b : i ≠ j) :
    Cross C (R i) (R j) 0 0 := by
  have u := lost i (p.via_rest m)
  have v := lost j (p.via_rest n)
  refine ⟨(p.cut.disjoint _ (p.cut.via m) _ (p.cut.via n) b).mono
    (p.small m).1 (p.small n).1,fun l x k y => ?_⟩
  have t := u.stage.link v.stage p.project
    (p.cut.orth _ (p.cut.via n) _ (p.cut.via m) b.symm)
    (u.outer l (by simpa [residue,m] using x)) (v.outer k (by simpa [residue,n] using y))
  simpa using t

theorem join (m : i ∈ P) (n : j ∈ M) :
    Cross C (A i).zone (R j) (A i).normal (C (A i).pivot) := by
  obtain ⟨v,x⟩ := mem_sdiff.mp (p.live m)
  have d : i ≠ j := fun e => x (e.symm ▸ n)
  apply (p.active m).cut p.clean.alt
    ((p.cut.disjoint i v j (p.cut.via n) d).mono_right (p.small n).1)
  intro l y z b
  have u := lost j (p.via_rest n)
  exact u.stage.link (p.old_live m) p.project
    (p.cut.orth _ v _ (p.cut.via n) d)
    (u.outer l (by simpa [residue,n] using y)) ((p.old_live m).unused b)

omit lost in
theorem result : Restarted h C S D A M P N R := by
  obtain ⟨_,a⟩ := p.pool
  exact ⟨fun _ m w _ u e => p.safe a m w u e,p.sub,fun _ => p.small,
    fun _ => p.clean_part,fun _ m _ n => p.independent a m n,fun _ m _ n => p.join a m n⟩


end Restart
end FastLDMI.Arms.Restore
