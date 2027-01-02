import NR15.Root.HallGuard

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

theorem Ok.guard (m : i ∈ V) (n : j ∈ V) (d : Disjoint (e i).area (e j).area)
    (p : Offset K S e i x) (q : Offset K S e j y) : Hollow.link K x y = 0 := by
  obtain ⟨a,b,g,k,rfl⟩ := p
  have t := Guard.link k (fun _ s => Offset.avoid w.toFile n q (w.bounded _ m s) (disjoint_left.mp d s))
  unfold Hollow.link at t
  rw [Hollow.link,add_dotProduct,w.yard.form.skew b y,t,neg_zero,add_zero]
  obtain ⟨c,u,l,h,rfl⟩ := q
  have z := Guard.link h (fun _ s => g.1 _ (fun r =>
    disjoint_left.mp d ((w.valid _ m).contained r) s))
  unfold Hollow.link at z
  rw [mulVec_add,dotProduct_add,z,add_zero]
  exact w.wall (w.sub m) (w.sub n) (fun e =>
    w.toFile.distinct (w.sub m) (w.sub n) d (by rw [e])) d g l

theorem Ok.guard_bound (m : i ∈ V) (p : Offset K S e i x) (α : Bool) :
    (K *ᵥ x) (t α) = 0 := by
  obtain ⟨a,b,g,k,rfl⟩ := p
  rw [mulVec_add,Pi.add_apply,w.bound _ m _ _ g,k.2 _ (fun v =>
    w.freed _ (mem_union_left _ (w.bounded _ m v))),add_zero]

theorem Ok.guard_near (m : i ∈ V) (p : Offset K S e i x)
    (d : ∀ j ∈ P, j ≠ i → Disjoint (e i).area (e j).area) :
    Bay.Near K P (domain e) (weight e) t i x := by
  refine ⟨w.guard_bound m p,?_⟩
  intro j q n y z
  by_cases a : j ∈ V
  · exact w.guard a m (d _ q n).symm (ordinary z) p
  rw [w.solo (mem_sdiff.mpr ⟨w.best.sub q,a⟩) z,Hollow.link,zero_dotProduct]

end NR15.Root.Hall
