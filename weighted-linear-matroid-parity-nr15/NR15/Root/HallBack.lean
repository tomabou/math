import NR15.Root.HallNoSignal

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

variable {E J D H : Finset ℕ} {k₀ : I → I} {M₀ : Finset I}

structure Back (K : Matrix I I F) (h k : I → I) (ρ : I → ℕ) (R P : Finset ℕ)
    (e : ℕ → Role I F) (t : Bool → I) (j : ℕ) (X : Finset I) : Prop where
  tier : (e j).tier = true
  near : Bay.Wing K P (domain e) (chosen e) (weight e) t j X
  grow : ∀ Q, Live k X Q → ∃ Y W, Weak h ρ (chosen e j) Y ∧ Live h (e j).area Y ∧
    Y ≠ chosen e j ∧ Expand K W Y (chosen e j ∪ Q) ∧ (∀ l ∈ W, weight e j l = 0) ∧
    ∀ l ∈ W, ∀ i ∈ R, patchRow K e j i l = 0

variable (w : Ok K h ρ S U R V e t P)
include w

theorem Ok.no_larger (p : motion K R V e t P E C) (g : Flush K (mass e t P) B Z)
    (r : arrived K R V e t P C i) (u₀ : Safe e P V i) (m : out e i ∈ Z)
    (j₀ : j ∈ P ∩ V) (b : Back K h k₀ ρ R P e t j X)
    (q : Live k₀ X Q) :
    ¬ Hit K (chosen e j ∪ Q) (weight e j)
      (emits K (axis F (out e i) + shiftAt K (mass e t P) (out e i))) := by
  obtain ⟨T,l,f,L,u,N,ep⟩ := unpack b.tier
  obtain ⟨Y,W,d,x,n,a,o,v⟩ := b.grow Q q
  have s : insert i P ⊆ R := insert_subset r.row.1 w.best.sub
  rw [chosen,ep] at d n
  rw [ep] at x
  have z := w.no_signal p g r u₀ m j₀ ep d x n
  have f₀ : weight e j = f := by rw [weight,ep]; rfl
  rw [← f₀] at z
  refine reduce_test (fun h => z (a.strong o ?_ h))
    (fun _ y l => w.marked g r u₀ m j₀ ep q.1 b.near y l)
  intro k p
  rw [Tilt.probe,Finset.sum_apply]
  exact sum_eq_zero fun j d => by rw [Pi.smul_apply,v _ p _ (s d),smul_zero]

theorem Ok.transmit (p : motion K R V e t P E C) (g : Flush K (mass e t P) B Z)
    (r : arrived K R V e t P C i) (u₀ : Safe e P V i) (m : out e i ∈ Z)
    (j₀ : j ∈ P ∩ V) (b : Back K h k₀ ρ R P e t j X) (s : X ⊆ Z)
    (d : Yard B k₀ X) (q : Moved K t R V P e v)
    (y₀ : y ∈ Space B k₀ X (K *ᵥ v j)) :
    (B *ᵥ y) (out e i) = 0 := by
  have a := (w.program.window w.selection j₀ b.near).transmit (w.screen q g) s
    (fun _ m => d.flat m) (g.at_axis m) (fun _ x => w.no_larger p g r u₀ m j₀ b x) y₀
  rwa [Hollow.link,axis_dot] at a

end NR15.Root.Hall
