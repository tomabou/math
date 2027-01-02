import NR15.Root.HallPrior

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

theorem Morph.old_arm (p : i₀ ∈ T) (q : i₀ ∈ S) (n : i₀ ≠ h i₀) : i₀ ≠ k₀ i₀ := by
  intro r
  obtain ⟨j,m,b⟩ := w.after.arms _ p
  have t := w.after.all _ p _ m
  have a : j ≠ k₀ j := by rwa [m]
  by_cases v : h j ∈ X
  · obtain ⟨l,y,u,_,_,d⟩ := w.key t a v
    exact (w.fork _ y u).2 ((r.trans (m.symm.trans d)) ▸ q)
  have y := r.trans (m.symm.trans (w.still _ (w.out _ t a).1 v).2)
  exact n (by rw [y,w.before.idem])

theorem Morph.upper_arm (p : i₀ ∈ T) (n : i₀ ≠ k₀ i₀) (t : j₀ ∈ X)
    (b : j₀ ≠ h j₀) (m : h i₀ = h j₀) : ρ j₀ < ρ i₀ ∧ k₀ i₀ = d₀ j₀ := by
  obtain ⟨v,u⟩ := w.out _ p n
  obtain ⟨s,e⟩ := w.later _ t b _ v m u
  exact ⟨s.mp ⟨p,n⟩,e (s.mp ⟨p,n⟩)⟩

theorem Morph.from_socket (p : i₀ ∈ T) (n : i₀ ≠ k₀ i₀) (t : j₀ ∈ X)
    (b : j₀ ≠ h j₀) (m : k₀ i₀ = d₀ j₀) : h i₀ = h j₀ := by
  by_cases a : h i₀ ∈ X
  · obtain ⟨j,t',b',c,_,y⟩ := w.key p n a
    exact c.symm.trans (congrArg h (w.socket_inj t' b' t b (y.symm.trans m)))
  have u := (w.out _ p n).1
  exact False.elim ((w.fork _ t b).2 (((w.still _ u a).2.symm.trans m) ▸ w.before.hub u))

end NR15.Root.Hall
