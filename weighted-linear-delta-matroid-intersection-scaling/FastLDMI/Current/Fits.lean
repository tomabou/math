import FastLDMI.Current.Meter

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Current
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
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
variable {T : MM.Seed} {R β c b₀ y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}


structure Extends (M a : ℕ) (D C E : Finset V) (x y : Store V K) (g : Grove.Code.Result V K)
    (G : Finset V) (o : Event V K) (ζ : Option (Event V K)) (t : ℕ) : Prop where
  fences : Fences (C \ G) g
  factor : Crest.mask C (motion g) =
    Crest.mask (C \ G) (motion g) * prior ζ * (Veil.act o)⁻¹
  allowed : Praised G ζ
  equal : o.scope = G
  grows : Tower.Rise M a D C E x y o ζ t

def Gate (fast : Bool) (M a : ℕ) (C : Finset V) (x : Store V K)
    (d : Decision V K) (r : Option V) : Prop :=
  if fast then Picked M a C x d r else r = none

structure Fits (fast : Bool) (M a : ℕ) (D E C : Finset V) (x : Store V K)
    (g : Grove.Code.Result V K) (z : ℕ) : Prop where
  cap : C.card ≤ a
  size : 3*a ≤ 4*C.card
  all : Fences C g
  small : Gate fast M a C x g.climb none → M^2 + M^2 * C.card ≤ z
  large : ∀ h, Gate fast M a C x g.climb (some h) →
    let r := deliver C h x g
    ∃ t, Extends M a D C E x g.store g r.1 r.2.1 r.2.2 t ∧
      M^2 + M^2 * (C \ r.1).card + t ≤ z

theorem normal (z₀ : Scene P C x L) (w₀ : Hunt.Action x.m x.B x.q α f C d)
    (s : 2 ≤ M) (k₀ : Huge M a C x d h) (u : C ⊆ E) (r : E.card = a)
    (y₀ : Forest P (inside C) (Grove.clean C P.mate x d 1) N)
    (n₀ : Tier.Normal (Fintype.card V+1) .empty (inside C) (Grove.clean C P.mate x d 1))
    (t₀ : Affords M a D C (base C x d h) x (Grove.clean C P.mate x d 1) t) :
    let g := Grove.Code.outcome C P.mate x d 1 f
    let p := deliver C h x g
    Extends M a D C E x g.store g p.1 p.2.1 p.2.2 t := by
  obtain ⟨_,e,_,p⟩ := affect z₀ w₀ k₀ s
  have r₀ := praised z₀.trim p
  rw [e] at r₀
  exact ⟨other z₀ w₀, factor z₀ w₀ k₀ s y₀,r₀,e,
    Crest.rise z₀ w₀ k₀ s u r t₀ y₀ n₀⟩

theorem plain (z₀ : Scene P C x L) (w₀ : Hunt.Action x.m x.B x.q α f C d)
    (u : C.card ≤ a) (r : 3*a ≤ 4*C.card) (M : ℕ) (D E : Finset V) :
    Fits false M a D E C x (Grove.Code.outcome C P.mate x d 1 f) (M^2+M^2*C.card) := by
  exact ⟨u,r,fences z₀ w₀,fun _ => le_rfl,fun _ k => by simp [Gate] at k⟩


end
end FastLDMI.Current
