import FastLDMI.Current.Balance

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

variable {ξ ξ' : State V W K} {p₀ : Piece V K}


theorem heavy_data (v : Axis V) (w : Axis W) (C : Finset V) (g : Grove.Code.Result V K)
    (Z : Matrix V W K) (ρ : List (Event V K)) (G : Finset V) (o : Event V K)
    (ζ : Option (Event V K)) :
    let p := heavy v w C g (Z,ρ) (G,o,ζ)
    let y := light v w (C\G) g Z
    let b := push v w G o ζ y.val ρ
    p.val = b.val ∧ p.time ≤ 200*(v.len+1)+60*(C\G).card*w.len+b.time := by
  simp only [heavy,bind_val,bind_time,Pulse.fst,Pulse.snd,rest_val]
  refine ⟨trivial,?_⟩
  have := rest_le v C G
  have := light_le v w (C\G) g Z
  omega

theorem first_value (b : Extends M a D C E x y g G o ζ t)
    (v : Axis V) (w : Axis W) (Z : Matrix V W K) :
    value ((start v w G ζ (light v w (C\G) g Z).val).val,[o]) =
      value (Z,[]) * Crest.mask C (motion g) := by
  rw [value_nil,b.factor]
  change _ᵀ * Ridge.action true [o] = _
  rw [action_cons,(start_ok v w b.allowed _).1,light_val _ _ b.fences]
  have a : Ridge.action true ([] : List (Event V K)) = 1 := by simp [Ridge.action]
  rw [a,Matrix.one_mul,← Matrix.mul_assoc,← Matrix.mul_assoc]

theorem later_value (b : Extends M a D C E x y g G o ζ t)
    (p : Pile M a D C E x o' ρ u)
    (v : Axis V) (w : Axis W) (Z : Matrix V W K) :
    value ((light v w (C\G) g Z).val,o::Tower.append ζ o' ρ) =
      value (Z,o'::ρ) * Crest.mask C (motion g) := by
  have h := stays_pile p (b.grows.subset p)
  rw [b.equal] at h
  have l := (stays_mask b.fences.all).comm h
    (disjoint_left.mpr (fun _ b v => (mem_sdiff.mp v).2 b))
  change _ᵀ * Ridge.action true (o::Tower.append ζ o' ρ) =
    (Zᵀ * Ridge.action true (o'::ρ)) * _
  rw [b.factor,action_cons,← b.grows.cancel p,light_val _ _ b.fences]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Crest.mask (C\G) (motion g)) (Ridge.action true (o'::ρ)),l,
    Matrix.mul_assoc (Ridge.action true (o'::ρ))]


end
end FastLDMI.Current
