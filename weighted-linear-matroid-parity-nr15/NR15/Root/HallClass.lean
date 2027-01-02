import NR15.Root.HallMorph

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

variable (w : Morph K B h k₀ ρ d₀ S X T)
include w

theorem Morph.key (p : i₀ ∈ T) (a : i₀ ≠ k₀ i₀) (m : h i₀ ∈ X) :
    ∃ l ∈ X, l ≠ h l ∧ h l = h i₀ ∧ ρ l < ρ i₀ ∧ k₀ i₀ = d₀ l := by
  obtain ⟨_,l,t,u,b⟩ := fresh_arm w.before.idem w.choice m
  rw [w.before.idem] at b
  obtain ⟨z,v⟩ := w.out _ p a
  obtain ⟨r,e⟩ := w.later _ t u _ z b.symm v
  exact ⟨l,t,u,b,r.mp ⟨p,a⟩,e (r.mp ⟨p,a⟩)⟩

theorem Morph.socket_inj (p : l ∈ X) (a : l ≠ h l) (q : m ∈ X) (b : m ≠ h m)
    (e : d₀ l = d₀ m) : l = m := by
  have t := (w.fork _ p a).1.row l
  rw [e,(w.fork _ q b).1.row,ite_eq_left rfl] at t
  exact by_contra fun n => zero_ne_one ((ite_eq_right n).symm.trans t)

theorem Morph.class_of (p : i₀ ∈ T) (a : i₀ ≠ k₀ i₀) (q : j₀ ∈ T) (b : j₀ ≠ k₀ j₀) :
    k₀ i₀ = k₀ j₀ ↔ h i₀ = h j₀ := by
  have u := (w.out _ p a).1
  have v := (w.out _ q b).1
  by_cases c : h i₀ ∈ X
  · obtain ⟨l,t,g,o,_,e⟩ := w.key p a c
    by_cases d : h j₀ ∈ X
    · obtain ⟨m,r,y,z,_,f⟩ := w.key q b d
      rw [e,f,← o,← z]
      exact ⟨fun x => congrArg h (w.socket_inj t g r y x),
        fun x => congrArg d₀ (one_arm w.choice t g r y x)⟩
    rw [e,(w.still _ v d).2]
    exact iff_of_false (fun s => (w.fork _ t g).2 (s.symm ▸ w.before.hub v)) (fun s => d (s ▸ c))
  rw [(w.still _ u c).2]
  by_cases d : h j₀ ∈ X
  · obtain ⟨m,r,y,z,_,f⟩ := w.key q b d
    rw [f]
    exact iff_of_false (fun s => (w.fork _ r y).2 (s ▸ w.before.hub u)) (fun s => c (s.symm ▸ d))
  rw [(w.still _ v d).2]

end NR15.Root.Hall
