import FastLDMI.Current.Fits
import FastLDMI.Current.Hold

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Current
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p : ℕ} {s : Fin k → Event V K} {o : Event V K}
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
open Sift
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}


def dues (M R a : ℕ) (D C : Finset V) (μ : V → V) (j : V) (x y : Store V K)
    (l : ℤ) : ℤ :=
  Meter.released M (M^2) R C x y l + terms M R a D C μ j x y l

theorem dues_add (M R a : ℕ) (D C : Finset V)
    (μ : V → V) (j : V) (x y z : Store V K) (l r : ℤ) :
    dues M R a D C μ j x z (l+r) = dues M R a D C μ j x y l + dues M R a D C μ j y z r := by
  unfold dues
  rw [terms_add _ _ _ _ _ _ _ _ y]
  unfold Meter.released
  rw [Meter.credit_add _ _ _ _ (Meter.top M C y)]
  omega

local notation "out" => (Grove.clean C P.mate x d 1)

variable (z₀ : Scene P C x L) (w₀ : Hunt.Action x.m x.B x.q α f C d)
    (u : C ⊆ E) (r₀ : E.card = a) (r : 3*a ≤ 4*C.card)
    (b₀ : C.card ≤ 2^R) (j₀ : j ∈ C)
include z₀ w₀ u r₀ r b₀ j₀

theorem marked (s : 2 ≤ M) (d₀ : j ∈ D)
    (y₀ : Forest P (inside C) out N)
    (n₀ : Tier.Normal (Fintype.card V+1) .empty (inside C) out) :
    Fits true M a D E C x (Grove.Code.outcome C P.mate x d 1 f)
      (M^2 + (dues M R a D C P.mate j x out 1).toNat) ∧
      0 ≤ dues M R a D C P.mate j x out 1 := by
  have c := (card_le_card u).trans r₀.le
  have bounds (G : Finset V) (h : Choice M a C x d G) :
      M^2 * (C\G).card + (terms M R a D C P.mate j x out 1).toNat ≤
        (dues M R a D C P.mate j x out 1).toNat ∧
      0 ≤ dues M R a D C P.mate j x out 1 := by
    have := outside z₀ w₀ b₀ r h.1
    have := terms_pos z₀ w₀ h D r b₀ j₀
    unfold dues;omega
  have p : ∃ G, Choice M a C x d G := by
    by_cases e : ∃ h, Huge M a C x d h
    · obtain ⟨h,k⟩ := e
      exact ⟨_,k.avoid c,.inr ⟨_,rfl,k⟩⟩
    exact ⟨∅,⟨empty_subset _,fun _ _ _ k => e ⟨_,k⟩⟩,.inl rfl⟩
  obtain ⟨G,b⟩ := p
  refine ⟨⟨c,r,fences z₀ w₀,?_,?_⟩,(bounds _ b).2⟩
  · intro h
    have e := (bounds ∅ h).1
    rw [sdiff_empty] at e; omega
  intro h k
  change Huge M a C x d h at k
  have g : Choice M a C x d (base C x d h) := ⟨k.avoid c,.inr ⟨_,rfl,k⟩⟩
  refine ⟨_,normal z₀ w₀ s k u r₀ y₀ n₀ (can_pay z₀ w₀ g r b₀ j₀ d₀),?_⟩
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (bounds _ g).1 _


end
end FastLDMI.Current
