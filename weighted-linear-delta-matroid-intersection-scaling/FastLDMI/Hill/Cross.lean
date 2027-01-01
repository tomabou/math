import FastLDMI.Hill.Reserve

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


open Sum
variable {T₀ I₀ : Type} [Fintype T₀] [Fintype I₀] [DecidableEq T₀] [DecidableEq I₀]
    {S₀ : Chart T₀ I₀ K} {t₀ : Finset T₀} {d₀ : Finset I₀} {A₀ : Mat (Axes T₀ I₀) K}
    {Y : Store (Axes T₀ I₀) K} {Z₀ : Matrix (Axes T₀ I₀) (Axes T₀ I₀) K}
    {v₁ : Axis (Axes T₀ I₀)}

theorem switch (b : Glen.Plan kern K v₁ M β R) (d : a ≤ 4)
    (f : Forest (plant (S₀.forward A₀ t₀ d₀ a)) All Y Z₀)
    (p : Alt (plant (S₀.forward A₀ t₀ d₀ a)).mat)
    (r : ∀ i ∈ t₀, Y.q (inl i) = 2*S₀.price i)
    (z : S₀.Step t₀ d₀ A₀) (nn : S₀.nonneg) (c : ∀ e, S₀.tight ∅ e → e = ∅) :
    Billed M (axes t₀ d₀) Y := by
  apply cover b f p
  intro k s w e g _
  have y := Harvest.closed (w:=w) p (g.symm ▸ f) e
  obtain ⟨u,j,g'⟩ := Crossing.after y (by rw [e];exact r) nn c z
  refine ⟨u,j,g'.trans ?_⟩
  have : (axes t₀ d₀).card = t₀.card+2*d₀.card := by simp [axes,two_mul]
  have x := Nat.mul_le_mul_right d₀.card (Nat.mul_le_mul_left 2 d)
  omega


end
end FastLDMI.Hill
