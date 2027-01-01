import FastLDMI.Vine.More

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Vine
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
variable {c₀ c₁ : ℕ} {Z₄ : V → Matrix V V K}

open Water River
variable {w : Work V K} {v₁ v₂ : Pulse (Family V K)} {r₀ : River.Page V K}
   {rs₀ : List (River.Page V K)} {X₄ X₅ X₆ : Ink V K}

variable [DecidableEq K] {d₁ d₂ : Pulse (Roll V K)}


theorem write_ok (m : Control v M R level rate P Q D E j w) (seed : Store V K)
    (g : Road M R P Q D E C h q L τ r I t)
    (b : j ∈ I) (a : On P C L X₀.1)
    (p : Spring.Prepared v (I.card-1) r X₀ X₁) :
    Printed v M R level rate P Q D E j seed C h q L τ r t X₀ (write v w r τ X₁) := by
  induction g generalizing X₀ X₁ with
  | stop u k => exact last m seed u k b a p
  | down u z ih =>
    exact more m seed u z b a p (fun a p => ih b a p)

theorem printed (w₀ : Plan kern K v M β R)
    (s : Contract v M R level rate P Q D w) (u : Next level E)
    (a : E.card ≤ 2^R) (seed : Store V K) (g : Road M R P Q D E E h q L τ r I t)
    (d : On P E L X₀.1) (p : Spring.Prepared v (I.card-1) r X₀ X₁) :
    let z := write v w r τ X₁
    ∃ y Y N H l₀ p₀ z₀, Flow M E.card D E v Q.mate ∅ seed z.val.1 z.val.2 E y Y l₀ p₀ z₀ ∧
      Fixed M D P Q E h q L τ y N H ∧ Sent v E.card H X₀ Y ∧ l₀.length ≤ R*M ∧
      (z.time:ℤ)+(rate:ℤ)*↑(t+p₀+z₀:ℕ) + (rate:ℤ)*↑(80*radius M E D:ℕ) ≤
        ↑(total v r) + (rate:ℤ)*debit M R (level+1) D E (tree h q τ) y := by
  obtain ⟨j,k⟩ := g.last.1.hit
  obtain ⟨i,f⟩ := mem_inter.mp k
  have y := g.last.2 i
  have c : Control v M R level rate P Q D E j w := ⟨w₀.large,w₀.base,a,f,u,s⟩
  obtain ⟨y₁,Y,N,H,l₀,p₀,z₀,k,b,s,h₀,bill⟩ := write_ok c seed g i d p
  refine ⟨y₁,Y,N,H,l₀,p₀,z₀,k,b,s,?_,?_⟩
  · exact_mod_cast h₀.le.trans g.ceiling
  have t := Water.enough w₀ g.base.big.size.le g.base.toOld y b g.ceiling level
  have e := mul_le_mul_of_nonneg_left t (Int.natCast_nonneg rate)
  rw [mul_add] at e
  omega


end
end FastLDMI.Vine
