import NR15.Root.HallShelter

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


theorem Passage.star (p : i ∈ retained T e P V) (a : (e i).tier ≠ true) :
    UnitStar h (h (out e i)) (e i).area ∧
    out e i ∈ T ∧ out e i ≠ k₀ (out e i) ∧
    UnitStar k₀ (k₀ (out e i)) (reserve k₀ T e i) ∧
    out e i ∈ reserve k₀ T e i := by
  obtain ⟨m,z⟩ := mem_retained.mp p
  have v := w.valid _ m
  have s := w.atPin (w.sub m)
  have l : UnitStar h (h (out e i)) (e i).area ∧ out e i ≠ h (out e i) := by
    obtain ⟨Q,l,k,t⟩ := Valid_second v a
    rw [t] at v s
    rw [out,t,pin,(v.1.2 _).mp v.2.1]
    exact ⟨v.1,v.2.2⟩
  have q : out e i ∈ T := by
    rcases z with z|z
    · have c := w.stock m
      rw [(w.free_station m z).1] at c
      exact c s
    exact z.2
  have b := w.route.old_arm q (w.bounded _ m s) l.2
  have u := (w.route.in_carry v.closed q b).mpr s
  refine ⟨l.1,q,b,⟨w.route.after.idem _,fun j => ⟨?_,w.route.carry_closed v.closed _ u j⟩⟩,u⟩
  intro t
  obtain ⟨k,g,r,n,rfl|rfl⟩ := mem_carry.mp t
  · rw [w.route.after.idem]
    exact (w.route.class_of g n q b).mpr ((l.1.2 _).mp r)
  exact (w.route.class_of g n q b).mpr ((l.1.2 _).mp r)

theorem Passage.swap_star (p : i ∈ retained T e P V) (a : (e i).tier ≠ true) :
    current k₀ T e P i = .second (reserve k₀ T e i) (k₀ (out e i)) (out e i) := by
  rw [current]
  split
  next f =>
    have y := (mem_retained.mp p).1
    obtain ⟨Q,l,m,r⟩ := Valid_second (w.valid _ y) a
    have c := w.valid _ y
    rw [(w.free_station y f).1,(w.free_station y f).2 _ (w.atPin (w.sub y)),out,r]
    rw [r] at c
    rw [pin,(c.1.2 _).mp c.2.1]
    rfl
  rfl

theorem Passage.retain_valid (p : i ∈ retained T e P V) :
    (current k₀ T e P i).Valid B k₀ ρ := by
  obtain ⟨m,z|⟨d,_⟩⟩ := mem_retained.mp p
  · rw [current_free z]
    exact w.free_valid m z
  rw [w.swap_star p d]
  obtain ⟨_,_,b,y,n⟩ := w.star p d
  exact ⟨y,n,b⟩

theorem Passage.kept (p : i ∈ retained T e P V) :
    out e i ∈ reserve k₀ T e i := by
  obtain ⟨m,z|⟨d,_⟩⟩ := mem_retained.mp p
  · rw [(w.free_station m z).1]
    exact w.atPin (w.sub m)
  exact (w.star p d).2.2.2.2

end NR15.Root.Hall
