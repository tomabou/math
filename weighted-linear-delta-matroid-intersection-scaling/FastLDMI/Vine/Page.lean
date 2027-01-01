import FastLDMI.Water.End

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


abbrev Roll (V K : Type) := Ink V K × List (River.Page V K)
abbrev Writer (V K : Type) := Twig V K → Ink V K → Pulse (Roll V K)

def page (C J : Finset V) (a : Option V) (x : Store V K) (F : V → Store V K)
    (h : V) (l : ℤ) := do
  let c ← ref C
  let j ← ref J
  let b ← ref a
  let y ← ref x
  let g ← ref F
  let i ← ref h
  let t ← ref l
  ref (sheet c j b y g i t)

theorem page_val (C J : Finset V) (a : Option V) (x : Store V K) (F : V → Store V K)
    (h : V) (l : ℤ) :
    (page C J a x F h l).val = sheet C J a x F h l := rfl

theorem page_time (C J : Finset V) (a : Option V) (x : Store V K)
    (F : V → Store V K) (h : V) (l : ℤ) :
    (page C J a x F h l).time = 15 := rfl

def sheetList (C J : Finset V) (a : Option V) (x : Store V K)
    (F : V → Store V K) (h : V) (l : ℤ) := do
  let p ← page C J a x F h l
  let u ← ref []
  Pulse.cons p u

theorem sheetList_val (C J : Finset V) (a : Option V) (x : Store V K)
    (F : V → Store V K) (h : V) (l : ℤ) :
    (sheetList C J a x F h l).val = [sheet C J a x F h l] := rfl

theorem sheetList_time (C J : Finset V) (a : Option V) (x : Store V K)
    (F : V → Store V K) (h : V) (l : ℤ) :
    (sheetList C J a x F h l).time = 23 := rfl

def endPage (v : Axis V) (w : Work V K) (C : Finset V) (h : V)
    (x : Store V K) (l : ℤ) (X : Ink V K) := do
  let a ← ref (none : Option V)
  let J ← mask v fun _ => ref false
  let d ← Orchard.side v w C x a X
  let F ← Pulse.fst d
  let rs ← sheetList C J a x F h l
  let Y ← Pulse.snd d
  Pulse.join Y rs

theorem empty (v : Axis V) : (mask v fun _ => ref false).val = ∅ := by
  ext; simp [mask_val,Axis.mem_bits]

theorem endPage_val (v : Axis V) (w : Work V K) (C : Finset V) (h : V)
    (x : Store V K) (l : ℤ) (X : Ink V K) :
    let r := Orchard.side v w C x none X
    (endPage v w C h x l X).val = (r.val.2,[sheet C ∅ none x r.val.1 h l]) := by
  simp only [endPage,bind_val,ref_val,empty,Pulse.fst,Pulse.snd,sheetList_val,Pulse.join]

theorem endPage_time (v : Axis V) (w : Work V K) (C : Finset V) (h : V)
    (x : Store V K) (l : ℤ) (X : Ink V K) :
    (endPage v w C h x l X).time ≤ 100*(v.len+1)+(Orchard.side v w C x none X).time := by
  have := mask_le v (p:=fun _ => ref false) (n:=1) (fun _ => le_rfl)
  simp only [endPage,bind_time,bind_val,ref_val,ref_time,Pulse.fst,Pulse.snd,sheetList_time,
    Pulse.join]
  omega


end
end FastLDMI.Vine
