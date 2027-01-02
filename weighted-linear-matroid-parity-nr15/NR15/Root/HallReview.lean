import NR15.Root.HallPreview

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

def changed (e : ℕ → Role I F) (V J : Finset ℕ) (X : Finset I) :=
  J.filter (fun i => model e V X i ≠ chosen e i)

variable {E J D H : Finset ℕ} (w : Trial K h ρ S U R V e t)
include w

theorem Trial.review (s : Seed h ρ V e J X) (d : Supply h R V e J D X H)
    (best : ∀ j ∈ J, j ∈ P ∩ V ∧ Best R (test K V e t (incoming e)) P)
    (r : Bay.Rays K H V (model e V X) (weight e) (blend e H V v)) :
    ad K t R V H e (incoming e) (blend e H V v) (changed e V J X) := by
  refine Tilt.owned w.sub change_sub (fun _ m => blend_off m) ?_
  intro j m
  obtain ⟨z,n⟩ := mem_change.mp m
  obtain ⟨T,l,f,L,u,N,ep⟩ := unpack n
  have a := w.first_agree (v:=blend e H V v) d.sub d.away z ep
  have y : Realizes K h T f (model e V X j) (blend e H V v j) := by
    have b := d.proper.live _ z
    have c := r _ z
    rw [ep] at b
    rw [weight,ep] at c
    exact ⟨b,c⟩
  by_cases b : j ∈ J
  · have g := s.weak _ b
    rw [chosen,ep] at g
    refine (w.brand (best _ b).2 (best _ b).1 ep).front y ?_ ?_ a (fun _ _ => rfl)
    · rw [model,ite_eq_left (s.sub b),ep]; exact g
    intro c
    have h := (mem_filter.mp c).2
    rw [chosen,ep] at h
    exact h

  have eq := ((d.slate.tuned _ z).1 _ _ _ _ _ _ ep).resolve_left b
  subst N
  have k := w.valid _ (mem_inter.mp z).2
  rw [ep] at k
  refine Tilt.fresh y (fun h => b (mem_filter.mp h).1) a (fun _ _ => rfl) ?_ k.2
  intro i _
  rw [logical,incoming,ep]
  rfl

end NR15.Root.Hall
