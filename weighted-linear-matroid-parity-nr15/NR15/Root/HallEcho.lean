import NR15.Root.HallSafe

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

theorem Ok.contact (r : i ∈ R) (u : Safe e P V i) (q : Moved K t R V P e v)
    (s : j ∈ P ∩ V) : logical K e v j i = (K *ᵥ v j) (out e i) := by
  have b := (mem_inter.mp s).2
  rcases w.equalArea r (w.sub b) with d|d
  · exact w.entry r (w.sub b) d
  have h := u _ s d
  obtain ⟨T,l,m,z⟩ := Valid_second (w.valid _ b) h
  rw [logical,Tilt.col,patchRow,ite_eq_left d,zero_dotProduct,
    q.stays _ (fun p => h (mem_change.mp p).2),incoming,z,input,mulVec,dot_axis,
    w.hit_second b z r d]

theorem Ok.proj (r : i ∈ R) (u : Safe e P V i) (q : Moved K t R V P e v)
    (g : Flush K (mass e t P) B T) (m : out e i ∈ T) :
    Project V (logical K e v) (terminal K e (t true)) (terminal K e (t false)) P i
      (echo K e t P i) := by
  apply Hollow.project (w.screen q g).model (g.at_axis m) _ (echo_mark P)
  rintro (j|α)
  · rw [Hollow.link,axis_dot]
    exact (w.contact r u q j.property).symm
  rw [Hollow.link,axis_dot]
  change K (out e i) ⬝ᵥ axis F (t α) = _
  rw [dot_axis]
  cases α <;> rfl


theorem Ok.transfer (p : motion K R V e t P E C) (g : Flush K (mass e t P) B T)
    (r : arrived K R V e t P C i) (u : Safe e P V i) (m : out e i ∈ T) :
    Project V (logical K e (incoming e)) (terminal K e (t true)) (terminal K e (t false))
      P i (echo K e t P i) := by
  obtain ⟨v,q⟩ := w.move w.best
  exact Pivot.inverse p q.rights (w.lifted q).ok r (w.proj r.row.1 u q g m)

end NR15.Root.Hall
