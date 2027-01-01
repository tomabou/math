import FastLDMI.Current.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Brook
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise Current
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}


def Rotates (C : Finset V) (L N A : Matrix V V K) :=
  Stays C A ∧ ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span (inside C) e → A.submatrix e e = bridge N L e

theorem no_turn (p : Forest P (inside C) x L) : Rotates C L L 1 := by
  refine ⟨stays_one,?_⟩
  intro U _ _ e s
  rw [Matrix.submatrix_one _ s.inj,bridge,mul_nonsing_inv _ (p.unit s)]

theorem Rotates.mul (p : Rotates C L B A) (q : Rotates C B N Y₀)
    (u : Forest P (inside C) x B) : Rotates C L N (A*Y₀) := by
  refine ⟨p.1.mul q.1,?_⟩
  intro U _ _ e s
  rw [p.1.1.left s,p.2 s,q.2 s,bridge_comp (u.unit s)]

theorem masked_sub (s : Span (inside C) e) (A : Matrix V V K) :
    (Crest.mask C A).submatrix e e = A.submatrix e e :=
  Matrix.ext fun _ _ => if_pos (s.mem _)

theorem tick (z₀ : Scene P C x L) (k₀ : Grove.Code.Done P C x L α f g) :
    Rotates C L (Grove.basis C P.mate x g.climb 1 L) (Crest.mask C (motion g)) := by
  have b := k₀.pass.scene
  have k := Small.tick_motion z₀ k₀
  refine ⟨stays_mask (by rw [k];exact z₀.border.mul b.border.inv),?_⟩
  intro U _ _ e s
  rw [masked_sub s,k,z₀.border.left s,bridge,b.border.sub_inv s b.forest.whole.2.1]

def Ready (M R a : ℕ) (D E C : Finset V) (j : V) : Prop :=
  2 ≤ M ∧ C ⊆ E ∧ E.card = a ∧ 3*a ≤ 4*C.card ∧ C.card ≤ 2^R ∧ j ∈ C ∧ j ∈ D

def Normal (C : Finset V) (x : Store V K) :=
  Tier.Normal (Fintype.card V+1) .empty (inside C) x

theorem normal_tick (z₀ : Scene P C x L) (n₀ : Normal C x)
    (k₀ : Grove.Code.Done P C x L α f g) : Normal C g.store := by
  apply Small.Knots.normal _ k₀.pass.scene
  rw [k₀.eqn]
  exact (toKnots z₀ n₀).clean z₀ k₀.found


end
end FastLDMI.Brook
