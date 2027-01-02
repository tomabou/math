import NR15.Root.HallTrial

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

variable {E J D H : Finset ℕ} (w : Trial K h ρ S U R V e t)
include w

theorem Trial.agree (s : j ∈ V) (ep : e j = .first T l f L u N)
    (n : ∀ k ∈ E, j < k → (e k).area ≠ T) :
    Tilt.Agree R V (logical K e (incoming e)) (logical K e v)
      (terminal K e (t true)) (terminal K e (t false)) j (patchRow K e j) L E := by
  intro p m
  obtain ⟨k,a,b,L',N',g⟩ := w.first _ s _ _ _ _ _ _ ep _ m
  have y : (e j).area = (e k).area := by rw [ep,g]; rfl
  have z : out e j = out e k := by rw [out,out,ep,g]; rfl
  refine .inr ⟨k,a,b,fun r => n k r b (by rw [g]; rfl),twins y z,twins y z,?_⟩
  intro i _
  simp only [logical,Tilt.col,incoming,patchRow,y,g,input]

theorem Trial.brand (r : Best R (test K V e t (incoming e)) P)
    (s : j ∈ P ∩ V) (ep : e j = .first T l f L u N) :
    Tilt.Brand R V (logical K e (incoming e)) (terminal K e (t true))
      (terminal K e (t false)) j (patchRow K e j) K h ρ T f L u := by
  have a := w.valid _ (mem_inter.mp s).2
  rw [ep] at a
  refine Tilt.brand r w.sub s ?_ ?_ a.2
  · intro p m
    rcases w.agree (E:=∅) (v:=incoming e) (mem_inter.mp s).2 ep
      (fun _ z => False.elim (notMem_empty _ z)) _ m with z|⟨k,b,c,_,n,_,u⟩
    · exact .inl z
    exact .inr ⟨k,b,c,n,u⟩
  intro i _
  rw [logical,incoming,ep]
  rfl

end NR15.Root.Hall
