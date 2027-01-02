import NR15.Root.HallProper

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

def blend (e : ℕ → Role I F) (P V : Finset ℕ) (v : ℕ → I → F) (j : ℕ) :=
  if j ∈ change P V e then v j else incoming e j

theorem blend_off (m : i ∉ change P V e) :
    logical K e (blend e P V v) i = logical K e (incoming e) i := by
  rw [logical,logical,blend,ite_eq_right m]

theorem blend_on (m : i ∈ change P V e) :
    logical K e (blend e P V v) i = logical K e v i := by
  rw [logical,logical,blend,ite_eq_left m]

variable {E J D H : Finset ℕ} (w : Trial K h ρ S U R V e t)
include w

theorem Trial.first_agree (s : P ⊆ R) (d : Separated e P) (m : j ∈ P ∩ V)
    (ep : e j = .first T l f L u N) :
    Tilt.Agree R V (logical K e (incoming e)) (logical K e v)
      (terminal K e (t true)) (terminal K e (t false)) j (patchRow K e j) L (change P V e) := by
  apply w.agree (mem_inter.mp m).2 ep
  intro k p a z
  have y := (mem_inter.mp (mem_change.mp p).1).1
  exact w.toFile.distinct (s y) (s (mem_inter.mp m).1)
    (d _ y _ (mem_inter.mp m).1 a.ne') (by rw [ep,z]; rfl)

theorem Trial.select (a : Best R (test K V e t (incoming e)) P) :
    ∃ v, Bay.Rays K P V (chosen e) (weight e) (blend e P V v) := by
  have at₀ (j) : ∃ x, j ∈ change P V e → Ray K (chosen e j) (weight e j) x := by
    by_cases m : j ∈ change P V e
    · obtain ⟨T,l,f,L,u,N,r⟩ := unpack (mem_change.mp m).2
      obtain ⟨y,_,t⟩ := (w.brand a (mem_change.mp m).1 r).actual
      refine ⟨y,fun _ => ?_⟩
      rw [chosen,weight,r]
      exact t
    exact ⟨0,fun t => False.elim (m t)⟩
  choose v hv using at₀
  refine ⟨v,?_⟩
  intro j m
  by_cases y : j ∈ change P V e
  · rw [blend,ite_eq_left y]; exact hv _ y
  have d := fun p => y (mem_change.mpr ⟨m,p⟩)
  rw [blend,ite_eq_right y,(w.proper a).same _ m d]
  exact (w.second_ray (mem_inter.mp m).2 d).2

end NR15.Root.Hall
