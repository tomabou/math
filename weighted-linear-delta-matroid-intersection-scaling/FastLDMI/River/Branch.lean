import FastLDMI.River.Price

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


def Works (M a β R : ℕ) (D E : Finset V) (v : Axis V) (μ : V → V)
    (n : ℕ) (run : Runner V K) :=
  ∀ {J x X rs C y Y l p z}, Flow M a D E v μ J x X rs C y Y l p z →
    l.length ≤ R*M → rs.length ≤ 2^n → ∀ {Z}, Rows v J C Z X →
    (run C x Z rs).Ensures (fun t => t = (y,l)) (cost M β R n (C.card-J.card) p z)

theorem branch_ok (w₀ : Current.Layout T K v v E M a (M^2) β R)
    (good : Works M a β R D E v μ n run)
    (u : Flow M a D E v μ J x X₀ rs I x₀ X₁ l₁ p₁ z₁)
    (w : Flow M a D E v μ I x₀ X₁ rs' C y X₂ l₂ p₂ z₂)
    (e : Rows v J C X₃ X₀) (o : (l₁++l₂).length ≤ R*M)
    (b : rs.length ≤ 2^n) (d : rs'.length ≤ 2^n) :
    (branch T v E M a run C x X₃ rs rs').Ensures (fun t => t = (y,l₁++l₂))
      (50+l₁.length*12 + 10*stepFee β R (M^2*(C.card-I.card+1)+z₁) +
        cost M β R n (I.card-J.card) p₁ z₁ + cost M β R n (C.card-I.card) p₂ z₂) := by
  rw [List.length_append] at o
  have t : l₁.length ≤ R*M := by omega
  have l := good u t b (first e w.extend.1)
  have r := Atlas.transfer_ok w₀ u.line t X₃ w.extend.1
  have a := second e u.extend.1 u.block
  rw [← u.exit] at a
  have m := good w (by omega) d a
  obtain ⟨j,k⟩ := boundary_ok w
  unfold branch
  refine Ensures.mono (n:=5+1+(cost M β R n (I.card-J.card) p₁ z₁+1+
    (3+(2+(3+(10*stepFee β R (M^2*(C.card-I.card+1)+z₁)+1+
      (cost M β R n (C.card-I.card) p₂ z₂+1+(17+l₁.length*12)))))))) ?_ (by omega)
  apply Pulse.fixed j k
  apply l.then_do
  rintro _ rfl
  apply after_time (n:=2) le_rfl
  apply local_read
  apply after_time (n:=2) le_rfl
  apply r.then_do
  rintro _ rfl
  apply m.then_do
  rintro _ rfl
  exact paste_ok _ _


end
end FastLDMI.River
