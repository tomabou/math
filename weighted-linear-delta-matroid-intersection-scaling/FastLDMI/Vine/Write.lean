import FastLDMI.Vine.Above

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


variable [DecidableEq K]

def blank (X : Ink V K) : Pulse (Roll V K) := do
  let r ← ref []
  Pulse.join X r

def layer (v : Axis V) (w : Work V K) (u : Writer V K) (r : List (Event V K))
    (o : Event V K) (X : Ink V K) (l : ℤ) (_ : V → K) (b : Bed V K) (a : V → Twig V K) := do
  let s ← ref b
  let t ← ref a
  let x ← ref (Store.mk s t)
  let C ← ref o.scope
  let h ← ref o.hub
  let p ← Pulse.head r
  Pulse.cases p (fun _ => endPage v w C h x l X) (topPage v w u C h x l X)

def write (v : Axis V) (w : Work V K) : List (Event V K) → Writer V K
  | [] => fun _ X => Pulse.inspect ([] : List (Event V K)) (fun _ => blank X) (fun _ _ => blank X)
  | o::r => fun τ X => Pulse.inspect (o::r) (fun _ => blank X) fun e s =>
      Grove.Code.inspectTwig τ (fun _ => blank X) (fun _ _ => blank X)
        (layer v w (write v w r) s e X)

theorem repack (x : Store V K) : Store.mk x.toBed x.nodes = x := rfl

theorem write_last (v : Axis V) (w : Work V K) (C : Finset V) (h : V) (l : ℤ)
    (f : V → K) (x : Store V K) (X : Ink V K) :
    let u := write v w [(stamp C h l f x.toBed)] (.fork l f x.toBed x.nodes) X
    let s := Orchard.side v w C x none X
    u.val = (s.val.2,[sheet C ∅ none x s.val.1 h l]) ∧
    u.time ≤ 500*(v.len+1)+s.time := by
  have g := endPage_time v w C h x l X
  simp only [write,inspect,Grove.Code.twig_val,Small.Code.tag_time,layer,bind_val,ref_val,
    bind_time,ref_time,Pulse.head,List.head?_nil,Pulse.cases,stamp,repack]
  exact ⟨endPage_val v w C h x l X,by omega⟩

theorem write_more (v : Axis V) (w : Work V K) (C : Finset V) (h : V) (l : ℤ)
    (f : V → K) (x : Store V K) (X : Ink V K)
    (d : r.head? = some o) :
    let u := write v w ((stamp C h l f x.toBed)::r) (.fork l f x.toBed x.nodes) X
    let s := Orchard.side v w C x (some o.hub) X
    let t := write v w r (x.nodes o.hub) s.val.2
    u.val = (t.val.1,t.val.2 ++ [sheet C o.scope (some o.hub) x s.val.1 h l]) ∧
    (t.val.2.length ≤ v.len → u.time ≤ 500*(v.len+1)+s.time+t.time) := by
  have g := topPage_time v w (write v w r) C h x l X o
  have a := topPage_val v w (write v w r) C h x l X o
  simp only [write,inspect,Grove.Code.twig_val,Small.Code.tag_time,layer,bind_val,ref_val,
    bind_time,ref_time,Pulse.head,d,Pulse.cases,stamp,repack]
  exact ⟨a,fun e => by omega⟩


end
end FastLDMI.Vine
