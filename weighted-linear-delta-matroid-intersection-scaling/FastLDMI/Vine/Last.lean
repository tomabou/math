import FastLDMI.Vine.Budget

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


local notation "o₀" => (stamp C h l f (Store.toBed x))
local notation "τ₀" => (Twig.fork l f (Store.toBed x) (Store.nodes x))
local notation "ζ₀" => (Amber.released M D C h q l f x)

theorem last (m : Control v M R level rate P Q D E j w) (seed : Store V K)
    (g : Frame M R P Q D E C h q L l f x B)
    (k : ∀ i, ¬ Large M E.card D (part C x.m i))
    (b : j ∈ C) (a : On P C L X₀.1)
    (p : Spring.Prepared v (C.card-1) [o₀] X₀ X₁) :
    Printed v M R level rate P Q D E j seed C h q L τ₀ [o₀] ζ₀ X₀
      (write v w [o₀] τ₀ X₁) := by
  have p₀ := Orchard.side_ok m.small (Orchard.last m.next g a k p)
  obtain ⟨H,Y,Z,d,u⟩ := p₀.valid
  have r := Orchard.rest_sent p u
  have e := Harbor.bottom (C:=C) ⟨h,g.root⟩ x seed
    (Orchard.side v w C x none X₁).val.1 Z
  have e₀ := card_pos.mpr (show C.Nonempty from ⟨h,g.root⟩)
  obtain ⟨y,N,H',l₀,p',z,edge,done,sent,len,g₁,g₂⟩ :=
    Harbor.launch g.forest g.scope.raise g.branch d e (m.ready g b) m.ground a g.big.size r
      (by omega)
  obtain ⟨val,time⟩ := write_last v w C h l f x X₁
  refine ⟨y,_,N,H',l₀,p',z,?_,done,sent,?_,?_⟩
  · rw [val]
    exact Flow.one edge
  · simpa [Amber.height,stamp] using len
  have t := Water.final_page g b (d.children g.forest g.scope.raise) g₁ g₂ level
  have c := leaf_time time p₀.cost t
  rw [show Amber.height [o₀] = l by simp [Amber.height,stamp],
    total,List.length_singleton,mul_one]
  exact c


end
end FastLDMI.Vine
