import FastLDMI.Dell.Return

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Dell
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


theorem run_ok (b : Glen.Plan kern K v M β R) (g : Whole M R P Q D x L)
    (a : A = Table.inBasis L (-P.mat)) :
    let p := run kern v M R D P.mate P.pay Q.pay x A
    ∃ N, Converted M D P Q x p.val.1 L N ∧ p.val.2 = Table.inBasis N (-Q.mat) ∧
      (p.time:ℤ) ≤ ↑(300*(v.len+1)^2:ℕ) +
        (Fir.tariff β R:ℤ)*debit M R (3*R) D univ x p.val.1 := by
  have u : On P univ L A := by
    subst A
    have c := g.forest
    rw [univAll] at c
    intro U _ _ e s
    exact Harbor.here c s
  obtain ⟨N,Z,k,d,s⟩ := gathered g u (gather_ok b g u)
  have e := make_val v k d
  have h := run_le kern v M R D P.mate P.pay Q.pay x A
  change (run kern v M R D P.mate P.pay Q.pay x A).time ≤
    (gather v (work kern v M R P Q D x) x A).time + _ at h
  let r := gather v (work kern v M R P Q D x) x A
  have z : (run kern v M R D P.mate P.pay Q.pay x A).val =
      (joined univ x (answers r.val.1 Z),r.val.2.1) := by
    exact Prod.ext e rfl
  dsimp only
  rw [z]
  refine ⟨N,k,d,?_⟩
  have n : v.len+1 ≤ (v.len+1)^2 := by nlinarith
  dsimp only [r]
  omega


end
end FastLDMI.Dell
