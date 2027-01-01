import FastLDMI.Dell.Main
import FastLDMI.Reframe.Estimate
import FastLDMI.Crossing.Main
import FastLDMI.Stash.Final

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Hill
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V}  {Z : Matrix V W K} {ρ : List (Event V K)}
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

variable {H₁ H₂ H₃ : Matrix V V K} {p₀ : V} {r : List (Event V K)} 
open Brook

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


open Harbor
variable {p : ℕ} {is : List V} {u₁ u₂ : ℕ}


variable {kern : MM.Kernels} {z₀ : Answer V K} {d₀ : ℕ}



open Glen
variable {root : V} {tail : List (Event V K)} {top₀ : Event V K} {a₀ : Option V}

variable {a₁ a₂ : ℤ}

open Amber
variable {level rate : ℕ}


open Orchard
variable {w : Work V K} {seed : Store V K} {p₁ p₂ : Pulse (Family V K)}

variable [DecidableEq K]

open Dell


/-- A single bound, usable both at observation and on either side of a rise. -/
def Billed (M : ℕ) (D : Finset V) (x : Store V K) :=
  Stash.reserve M D univ x ≤ 30*M^3*D.card

theorem cover (b : Glen.Plan kern K v M β R) (f : Forest P All x L) (p : Alt P.mat)
    (cost : ∀ {k : ℕ} {s : Fin k → Event V K} (w : Unroll.Path P ∅ s),
      w.x k = stripe x → w.L k = L → k ≤ Fintype.card V → Conjugate.Spread s D (5*D.card)) :
    Billed M D x := by
  obtain ⟨⟨_,g⟩,e,_⟩ := Unroll.verified v (Harvest.Code.nilPivot p _) f
  obtain ⟨w,_,_,h,r⟩ := g.path
  obtain ⟨c,t,a⟩ := cost w h r e
  have z : Fintype.card V ≤ M^3 := by
    rw [← v.length_eq]
    exact b.base.trans (Nat.pow_le_pow_right (by have := b.large;omega) (by decide))
  exact (Stash.upper z w t h).trans ((Nat.mul_le_mul_left _ a).trans (le_of_eq (by ring)))

theorem any (b : Glen.Plan kern K v M β R) (f : Forest P All x L) (p : Alt P.mat) :
    Billed M univ x := by
  apply cover b f p
  intro k s w h r t
  refine ⟨fun _ => 1,?_,by simp;omega⟩
  intro i q l u _ _ _
  have a := card_le_card (filter_subset
    (fun a => Crossing.start s i a ≤ q ∧ q ≤ Crossing.start s i a + 2*(s a).len)
    (Crossing.window s i l u))
  change (Crossing.overlap s i q _).card ≤ _ at a
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  omega


end
end FastLDMI.Hill
