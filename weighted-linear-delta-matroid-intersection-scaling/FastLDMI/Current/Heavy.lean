import FastLDMI.Current.Equal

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


set_option maxHeartbeats 160000 in
theorem heavy_ok (F : Layout T K v w E M a m β R)
    (H : Hold M a D C E x ρ u) (b : Extends M a D C E x y g G o ζ t)
    (z₀ : M^2 + M^2 * (C\G).card + t ≤ z) (Z : Matrix V W K) :
    Advances M a m β R D C E y (Z,ρ) u (Crest.mask C (motion g))
      (2*price β R*z) (heavy v w C g (Z,ρ) (G,o,ζ)) := by
  have k : M^2+t ≤ z := by omega
  have c := overhead F z₀
  have g₀ : G.card ≤ a := by rw [← b.equal]; exact b.grows.size
  cases H with
  | empty =>
    obtain ⟨e,l⟩ := heavy_data v w C g Z [] G o ζ
    let X := (light v w (C\G) g Z).val
    obtain ⟨q,r⟩ := push_empty v w G o ζ X
    have w₀ := e.trans q
    change _ ≤ _+(push v w G o ζ X []).time at l
    rw [r] at l
    constructor
    · rw [w₀]; exact first_value b v w Z
    · rw [w₀]; exact le_rfl
    refine ⟨t,by rw [w₀];exact .busy b.grows.first,?_⟩
    rw [w₀]
    have a₀ := opening F k o
    have m₀ := prefund F g₀
    have b₀ := (start_ok v w b.allowed X).2
    simp only [Prod.snd]
    linarith only [a₀,m₀,c,b₀,l,Nat.zero_le v.len]
  | @busy o' ρ u p =>
    obtain ⟨e,l⟩ := heavy_data v w C g Z (o'::ρ) G o ζ
    obtain ⟨q,r⟩ := push_cons v w G o ζ (light v w (C\G) g Z).val o' ρ
    have w₀ := e.trans q
    rw [r] at l
    constructor
    · rw [w₀]; exact later_value b p v w Z
    · rw [w₀]
      cases ζ <;> simp [Tower.append]
    refine ⟨u+t,by rw [w₀]; exact .busy (b.grows.continueOn p),?_⟩
    rw [w₀]
    simp only [Prod.snd]
    have r₀ := extending k o o' ζ ρ u a m β R
    linarith only [l,c,r₀,Nat.zero_le v.len]


end
end FastLDMI.Current
