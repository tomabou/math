import FastLDMI.Gale.Mask

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}


variable {C : Matrix V V K} {F : I → Site V K} {U : Finset I}
namespace Pad
variable (w : Pad h B s f C a) (v : View h C univ a F U)
include w v

theorem pivot {k : I} (m : k ∈ U) (n : i ∉ s) (t : i ∈ (F k).zone) :
    (F k).pivot = i := by
  have r : ¬sees h C univ a (Star.unitVec K i) := by
    intro b
    apply ((w.exact _).mp b).flip.nonzero
    intro j u
    simp [Star.delta,show i ≠ j from fun e => n (e.symm ▸ u)]
  by_contra e
  have y := v.silent r m i t
  simp [Ne.symm e] at y

theorem sub {k : I} (m : k ∈ U) : (F k).zone ⊆ s := by
  intro i t
  by_contra z
  obtain ⟨j,y,x⟩ := w.paired i z
  have e := w.pivot v m (i := j) (fun l => z (w.base.whole j l _ y.symm))
    ((v.active _ m).whole i t _ y)
  exact x (e.symm.trans (w.pivot v m z t))

theorem view : View h B s f F U := by
  have ev (k : I) (m : k ∈ U) (x : V → K) (z : (F k).inside x)
      (j : V) (n : j ∈ s) : (B *ᵥ x) j = (C *ᵥ x) j := by
    change B j ⬝ᵥ x = C j ⬝ᵥ x
    rw [dotProduct_comm,dotProduct_comm _ x]
    exact support_dot z.1 fun _ l => (w.within _ n _ (w.sub v m l)).symm
  refine ⟨w.base,fun _ => w.sub v,?_,v.disjoint,?_,?_,?_,?_,
    fun r => (w.exact _).symm.trans (v.exact r)⟩
  · intro i m
    obtain ⟨l,k,u,e⟩ := v.active i m
    exact ⟨l,k,u,fun _ y => (e _ y).congr (fun _ n _ t =>
      w.within _ (w.sub v m n) _ (w.sub v m t)) (fun _ _ => ⟨rfl,rfl⟩)⟩
  · intro i p j q u x z l n
    rw [ev _ p _ z _ (w.sub v q n),ev _ p _ z _ (w.sub v q (v.active _ q).mem)]
    exact v.orth _ p _ q u x z _ n
  · intro i m j n
    rw [←w.normal _ (w.sub v m n),←w.normal _ (w.sub v m (v.active _ m).mem)]
    exact v.source i m _ n
  · exact fun _ n d => (w.normal _ n).symm.trans (v.off _ (mem_univ _) d)
  exact fun _ n d _ m _ z => (ev _ m _ z _ n).trans (v.vanish _ (mem_univ _) d _ m _ z)

end Pad


end
end FastLDMI.Gale
