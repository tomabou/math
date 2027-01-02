import NR15.Root.HallBlend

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

theorem change_sub : change P V e ⊆ V :=
  fun _ m => (mem_inter.mp (mem_change.mp m).1).2

def ad (K : Matrix I I F) (t : Bool → I) (R V P : Finset ℕ) (e : ℕ → Role I F)
    (u v : ℕ → I → F) (E : Finset ℕ) :=
  Tilt.Owned R V (logical K e u) (logical K e v)
    (terminal K e (t true)) (terminal K e (t false)) (change P V e) E

structure Moved (K : Matrix I I F) (t : Bool → I) (R V P : Finset ℕ)
    (e : ℕ → Role I F) (v : ℕ → I → F) : Prop where
  rays : Bay.Rays K P V (chosen e) (weight e) v
  stays : ∀ i ∉ change P V e, v i = incoming e i
  rights : ad K t R V P e (incoming e) v ∅
  back : ad K t R V P e v (incoming e) ∅

variable (w : Trial K h ρ S U R V e t)
include w

theorem Trial.real (a : Best R (test K V e t (incoming e)) P)
    (r : Bay.Rays K P V (chosen e) (weight e) v)
    (m : j ∈ P ∩ V) (ep : e j = .first T l f L u N) :
    Realizes K h T f u.2 (v j) := by
  have y := (w.proper a).live _ m
  have z := r _ m
  rw [chosen,ep] at y
  rw [chosen,weight,ep] at z
  exact ⟨y,z⟩

theorem Trial.move (a : Best R (test K V e t (incoming e)) P) :
    ∃ v, Moved K t R V P e v := by
  obtain ⟨v,r⟩ := w.select a
  have d := w.separated a.sub a.ok
  refine ⟨_,r,fun _ n => ite_eq_right n,?_,?_⟩
  · refine Tilt.owned w.sub change_sub (fun _ m => blend_off m) ?_
    intro j m
    obtain ⟨z,n⟩ := mem_change.mp m
    obtain ⟨T,l,f,L,u,N,ep⟩ := unpack n
    exact (w.brand a z ep).front (w.real a r z ep) (Weak.refl _ _ _)
      (fun h => False.elim (notMem_empty _ h)) (w.first_agree a.sub d z ep)
      (fun _ _ => rfl)
  refine Tilt.owned w.sub change_sub (fun _ m => (blend_off m).symm) ?_
  intro j m
  obtain ⟨z,n⟩ := mem_change.mp m
  obtain ⟨T,l,f,L,u,N,ep⟩ := unpack n
  exact (w.brand a z ep).back (w.real a r z ep) (w.first_agree a.sub d z ep)
    (fun _ _ => rfl) (fun _ m => blend_off m)

end NR15.Root.Hall
