import NR15.Root.HallRedirect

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

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}

variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w


theorem Passage.free_entry (p : i ∈ survivors T e P R V)
    (q : j ∈ retained T e P V) (d : Free e P j) :
    logical B (current k₀ T e P) (incoming (current k₀ T e P)) j i =
    logical B e (incoming e) j i := by
  have a : (current k₀ T e P i).area = (current k₀ T e P j).area ↔
      (e i).area = (e j).area := by
    rcases mem_union.mp p with t|t
    · rw [current_free (source_post (w:=w.toFile) w.best.sub t).1,current_free d]
    exact w.old_area t q
  rw [logical,logical,Tilt.col,Tilt.col,patchRow,patchRow,current_out]
  simp only [a]
  rw [incoming,incoming,current_free d]

theorem Passage.link_entry (p : i ∈ survivors T e P R V)
    (q : j ∈ rewired T e P V) :
    logical B (current k₀ T e P) (incoming (current k₀ T e P)) j i =
    B (out e i) (k₀ (out e j)) := by
  obtain ⟨m,n⟩ := mem_rewired.mp q
  have d := ((mem_retained.mp m).2.resolve_left n).1
  rw [logical,Tilt.col,patchRow,current_out]
  split
  next a =>
    rw [zero_dotProduct]
    have v := w.saved p
    have x : out e i ∈ reserve k₀ T e j := by
      rw [← w.kept_area m,← a,← current_out (k₀:=k₀) (T:=T) (P:=P)]
      rcases mem_union.mp p with b|b
      · rw [current_out,current_free (source_post (w:=w.toFile) w.best.sub b).1]
        exact w.atPin v.1
      rw [current_out,w.kept_area b]
      exact w.kept b
    have y := w.route.after.pin (w.stock (mem_retained.mp m).1 x)
    rw [((w.star m d).2.2.2.1.2 _).mp x] at y
    rw [w.route.after.form.entry,y,neg_zero]
  rw [incoming,w.swap_star m d,input,dot_axis]

theorem Passage.entry (p : i ∈ survivors T e P R V) (q : j ∈ retained T e P V) :
    logical B (current k₀ T e P) (incoming (current k₀ T e P)) j i =
    act P i (echo K e t P i) (redirected K T e P V j) := by
  have a := (mem_retained.mp q).1
  obtain ⟨r,_,s⟩ := w.saved p
  by_cases d : Free e P j
  · rw [w.free_entry p q d,w.turn.same _ (fun m => (mem_rewired.mp m).2 d)]
    exact w.freely a d r w.flush s (w.free_in a d) (w.free_state a d).1
  have n := mem_rewired.mpr ⟨q,d⟩
  obtain ⟨m,y⟩ := w.target n
  obtain ⟨o,_,_,_,v,_⟩ := w.next_socket n m y
  rw [w.link_entry p n,redirected,ite_eq_left n]
  exact w.socket_change m o v w.flush s (w.support (w.route.after.hub (w.stock a (w.kept q))))

end NR15.Root.Hall
