import NR15.Root.HallFail

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ} (w : Ok K h ρ S U R V e t P)
include w

theorem Ok.seed (r : Weak h ρ (pieces P V e) X) : Seed h ρ V e (P ∩ V) X := by
  refine ⟨inter_subset_right,fun _ m _ n => w.apart_at _ (mem_inter.mp m).1 _ (mem_inter.mp n).1,?_⟩
  intro i m k y
  have z := (w.picked.live _ m).1 y
  rcases r _ (mem_biUnion.mpr ⟨_,m,y⟩) with u|⟨j,p,g,d⟩
  · exact .inl (mem_inter.mpr ⟨u,z⟩)
  exact .inr ⟨j,mem_inter.mpr ⟨p,(w.valid _ (mem_inter.mp m).2).closed _ z _ g⟩,g,d⟩

theorem Ok.replaces (r : Weak h ρ (pieces P V e) X)
    (b : Supply h R V e (P ∩ V) (P \ V) X H) : Covers H P := by
  apply Covers.split (D:=V)
  · rw [b.units]; exact Covers.refl _
  intro i m n
  obtain ⟨k,z⟩ := (w.picked.live _ m).2.2
  have a : (X ∩ (e i).area).Nonempty := by
    rcases (w.seed r).weak _ m _ z with q|⟨j,p,_⟩
    · exact ⟨_,q⟩
    exact ⟨_,p⟩
  obtain ⟨j,p,e⟩ := b.slate.covers _ (mem_inter.mp m).2 a
  have t := (b.slate.tuned _ p).2.2 i m e.symm
  have d : i ≠ j := fun z => n (z.symm ▸ p)
  exact ⟨_,p,fun q => d (w.same_location w.best.sub w.apart_at
    (mem_inter.mp m).1 (mem_inter.mp q).1 e.symm),lt_of_le_of_ne t d⟩

theorem Ok.greatest (s : X ⊆ S) (x : Path.Choice h id X)
    (r : Weak h ρ (pieces P V e) X) (b : Nonsingular K (attempt X (coins P V e) t)) :
    X = pieces P V e := by
  obtain ⟨H,d⟩ := w.supply (w.seed r) x s (sdiff_subset_sdiff w.best.sub (Subset.refl V))
  obtain ⟨v,p,z⟩ := w.preview d w.best.ok.two b
  obtain ⟨rfl,y⟩ := Tilt.Owned.strict (w.review (w.seed r) d (fun _ m => ⟨m,w.best⟩) z)
    w.best d.sub p (w.replaces r d)
  rw [← d.all,pieces]
  refine biUnion_congr rfl ?_
  intro i m
  by_cases a : (e i).tier = true
  · exact by_contra fun n => y i (mem_inter.mp m).1
      (mem_change.mpr ⟨m,a⟩) (mem_filter.mpr ⟨m,n⟩)
  exact (d.proper.same _ m a).trans (w.picked.same _ m a).symm

theorem Ok.found :
    pieces P V e ⊆ S ∧ Path.Choice h id (pieces P V e) ∧
    coins P V e ⊆ U ∧ (coins P V e).card = 2 ∧
    Nonsingular K (attempt (pieces P V e) (coins P V e) t) := by
  obtain ⟨s,x⟩ := w.valid_pieces w.apart_at w.picked
  obtain ⟨p,r⟩ := w.hold w.best.sub
  have z := w.pivot
  rw [mass,w.union_eq w.best.sub w.picked] at z
  exact ⟨s,x,p,r.trans w.best.ok.two,z⟩

end NR15.Root.Hall
