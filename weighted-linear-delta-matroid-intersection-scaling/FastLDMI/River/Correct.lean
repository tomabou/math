import FastLDMI.River.Bisect

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.River
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}
variable [DecidableEq K]

variable {r r' : Page V K} {rs rs' rs₀ : List (Page V K)} {p₀ p₁ p₂ p₃ : ℕ} {z₀ z₁ z₂ : ℕ}
open Current

variable {run : Runner V K}


theorem run_short (w₀ : Current.Layout T K v v E M a (M^2) β R)
    (s : Flow M a D E v μ J x X₀ rs C y X₁ l₀ p₀ z₀) (e : Rows v J C X₂ X₀)
    (g : rs.length ≤ 1) (n : ℕ) :
    (divide T v E M a μ n C x X₂ rs).Ensures (fun t => t = (y,l₀))
      (cost M β R n (C.card-J.card) p₀ z₀) := by
  obtain _|⟨r,_|⟨r',l⟩⟩ := rs
  · cases s
  · exact (divide_one s.single e).mono (base_cost w₀ (Nat.sub_pos_of_lt s.single.strict) ..)
  simp at g

theorem divide_ok (w₀ : Current.Layout T K v v E M a (M^2) β R) (D : Finset V)
    (μ : V → V) (n : ℕ) :
    Works M a β R D E v μ n (divide (K:=K) T v E M a μ n) := by
  induction n with
  | zero =>
    intro J x X rs C y Y l p z s _ b Z r
    exact run_short w₀ s r b _
  | succ n ih =>
    intro J x X rs C y Y l p z s d b Z r
    rcases lt_or_ge 1 rs.length with k|k
    · exact run_many w₀ ih s r d k b
    exact run_short w₀ s r k _


end
end FastLDMI.River
