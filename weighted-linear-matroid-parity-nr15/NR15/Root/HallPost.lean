import NR15.Root.HallStarPost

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


theorem Passage.first_post (p : i ∈ retained T e P V)
    (a : current k₀ T e P i = .first X l f L u N) :
    Free e P i ∧ e i = .first X l f L u N := by
  obtain ⟨_,z|⟨d,_⟩⟩ := mem_retained.mp p
  · exact ⟨z,(current_free z).symm.trans a⟩
  rw [w.swap_star p d] at a
  contradiction

theorem Passage.second_post (p : i ∈ retained T e P V)
    (a : current k₀ T e P i = .second X l m) :
    (e i).tier ≠ true ∧ out e i = m ∧ reserve k₀ T e i = X ∧ k₀ m = l := by
  have n : (e i).tier ≠ true := by
    obtain ⟨_,z|⟨d,_⟩⟩ := mem_retained.mp p
    · rw [current_free z] at a
      rw [a]; exact Bool.false_ne_true
    exact d
  rw [w.swap_star p n] at a
  obtain ⟨d,g,r⟩ := Role.second.inj a
  exact ⟨n,r,d,r ▸ g⟩

theorem Passage.old_area (p : i ∈ retained T e P V) (q : j ∈ retained T e P V) :
    (current k₀ T e P i).area = (current k₀ T e P j).area ↔ (e i).area = (e j).area := by
  rw [w.kept_area p,w.kept_area q]
  have y := (mem_retained.mp p).1
  have z := (mem_retained.mp q).1
  constructor
  · intro a
    exact (w.equalArea (w.sub y) (w.sub z)).resolve_left fun d =>
      disjoint_left.mp (w.route.carry_apart (w.valid _ y).closed d) (w.kept p) (show out e i ∈ reserve k₀ T e j by rw [← a]; exact w.kept p)
  intro a
  rw [reserve,reserve,a]

theorem Passage.old_sep (p : i ∈ retained T e P V) (q : j ∈ retained T e P V) :
    Disjoint (current k₀ T e P i).area (current k₀ T e P j).area ↔
      Disjoint (e i).area (e j).area := by
  rw [w.kept_area p,w.kept_area q]
  have y := (mem_retained.mp p).1
  have z := (mem_retained.mp q).1
  refine ⟨fun b => (w.equalArea (w.sub y) (w.sub z)).resolve_right ?_,
    w.route.carry_apart (w.valid _ y).closed⟩
  intro a
  rw [reserve,reserve,a] at b
  exact disjoint_left.mp b (w.kept q) (w.kept q)

end NR15.Root.Hall
