import FastLDMI.Vine.Page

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


def topPage (v : Axis V) (w : Work V K) (u : Writer V K) (C : Finset V) (h : V)
    (x : Store V K) (l : ℤ) (X : Ink V K) (o : Event V K) := do
  let i ← ref o.hub
  let J ← ref o.scope
  let a ← ref (some i)
  let d ← Orchard.side v w C x a X
  let F ← Pulse.fst d
  let y ← ref x.nodes
  let τ ← Pulse.read y i
  let Y ← Pulse.snd d
  let z ← u τ Y
  let r ← Pulse.snd z
  let s ← sheetList C J a x F h l
  let rs ← River.chain r s
  let Z ← Pulse.fst z
  Pulse.join Z rs

theorem topPage_val (v : Axis V) (w : Work V K) (u : Writer V K) (C : Finset V) (h : V)
    (x : Store V K) (l : ℤ) (X : Ink V K) (o : Event V K) :
    let s := Orchard.side v w C x (some o.hub) X
    let r := u (x.nodes o.hub) s.val.2
    (topPage v w u C h x l X o).val = (r.val.1,r.val.2 ++
      [sheet C o.scope (some o.hub) x s.val.1 h l]) := by
  simp only [topPage,bind_val,ref_val,Pulse.fst,Pulse.snd,sheetList_val,chain_val,Pulse.join,Pulse.read]

theorem topPage_time (v : Axis V) (w : Work V K) (u : Writer V K) (C : Finset V) (h : V)
    (x : Store V K) (l : ℤ) (X : Ink V K) (o : Event V K) :
    let s := Orchard.side v w C x (some o.hub) X
    let r := u (x.nodes o.hub) s.val.2
    (topPage v w u C h x l X o).time ≤ 100+12*r.val.2.length+s.time+r.time := by
  let s := Orchard.side v w C x (some o.hub) X
  have z := chain_time (u (x.nodes o.hub) s.val.2).val.2
    [sheet C o.scope (some o.hub) x s.val.1 h l]
  simp only [topPage,bind_time,bind_val,ref_time,ref_val,Pulse.fst,Pulse.snd,
    sheetList_val,sheetList_time,Pulse.read,Pulse.join]
  unfold s at z
  omega


end
end FastLDMI.Vine
