import NR15.Root.HallRewire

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


theorem Passage.post_shift (p : i ∈ retained T e P V)
    (a : Unseen (domain (current k₀ T e P) i) (weight (current k₀ T e P) i) x) :
    Offset K S e i x ∧ Clear K (mass e t P) (Bay.stamp P (chosen e) (weight e)) x := by
  have s := (mem_retained.mp p).1
  by_cases z : Free e P i
  · rw [domain,weight,current_free z] at a
    exact ⟨ordinary a,w.program.clear w.selection (w.free_quiet s z a)⟩
  have r := mem_rewired.mpr ⟨p,z⟩
  obtain ⟨u,b⟩ := w.target r
  obtain ⟨d,_,_,_,c,m⟩ := w.next_socket r u b
  have f := w.program.clear w.selection (w.socket_input u d c)
  rw [domain,weight,w.swap_star p (((mem_retained.mp p).2.resolve_left z).1)] at a
  have y := unseen_pair a
  have v := w.atPin (w.sub (mem_inter.mp u).2)
  rw [← b] at v
  rw [y]
  refine ⟨foreign (Guard.shift m c v _),?_⟩
  intro g q e
  rw [Hollow.link,smul_dotProduct,← Hollow.link,f _ q e,smul_zero]

theorem Passage.post_on (p : i ∈ retained T e P V)
    (a : Unseen (domain (current k₀ T e P) i) (weight (current k₀ T e P) i) x) :
    On Z x := by
  have d := (w.retain_valid p).contained
  rw [w.kept_area p] at d
  exact a.1.mono (d.trans ((w.stock (mem_retained.mp p).1).trans w.support))

theorem Passage.wall_next (p : i ∈ retained T e P V) (q : j ∈ retained T e P V)
    (d : Disjoint (current k₀ T e P i).area (current k₀ T e P j).area)
    (a : Unseen (domain (current k₀ T e P) i) (weight (current k₀ T e P) i) x)
    (b : Unseen (domain (current k₀ T e P) j) (weight (current k₀ T e P) j) y) :
    Hollow.link B x y = 0 := by
  obtain ⟨v,g⟩ := w.move w.best
  have l := w.screen g w.flush
  obtain ⟨u,r⟩ := w.post_shift p a
  obtain ⟨t,s⟩ := w.post_shift q b
  rw [l.same (w.post_on q b) (w.post_on p a) s (l.mute r)]
  exact w.guard (mem_retained.mp p).1 (mem_retained.mp q).1 ((w.old_sep p q).mp d) u t

end NR15.Root.Hall
