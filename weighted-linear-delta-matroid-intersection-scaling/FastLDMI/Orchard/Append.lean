import FastLDMI.Orchard.Rows

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Orchard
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

variable {w : Work V K}

variable {p₁ p₂ : Pulse (Family V K)}


theorem append_val (v : Axis V) (w : Work V K) (C : Finset V) (x : Store V K) (i : V)
    (p : Pulse (Family V K)) :
    let u := w (part C x.m i) i x.q (x.nodes i) p.val.2
    (append v w C x i p).val = (Function.update p.val.1 i u.val.1,u.val.2) := by
  simp only [append,launch,bind_val,ref_val,Small.Code.sub_val];rfl

theorem append_time (v : Axis V) (w : Work V K) (C : Finset V) (x : Store V K) (i : V)
    (p : Pulse (Family V K)) :
    let u := w (part C x.m i) i x.q (x.nodes i) p.val.2
    (append v w C x i p).time+4 ≤ p.time + (u.time + 1000*(v.len+1)) := by
  have := Small.Code.sub_le v C x.m i
  simp only [append,launch,bind_time,bind_val,ref_time,ref_val,Small.Code.sub_val,
    Pulse.read,Pulse.fst,Pulse.snd,Pulse.put,Pulse.join]
  omega

theorem Row.push (a : Row v M R level rate P Q D C x B G n X₀ p₁ k)
    (s : Contract v M R level rate P Q D w)
    (b : Ready M R level P Q D C x B (insert i G) n X₀) (g : i ∉ G)
    (u : p₂.val = (append v w C x i p₁).val)
    (d : p₂.time ≤ (append v w C x i p₁).time+4) :
    Row v M R level rate P Q D C x B (insert i G) n X₀ p₂ k := by
  obtain ⟨H,Y,Z,h₁,h₂⟩ := a.valid
  have t := mem_insert_self i G
  have z : On P (part C x.m i) B p₁.val.2.1 := On.sent (b.on i t) h₂ h₁.confined (zone_disjoint g)
  obtain ⟨⟨N,H₁,p,q⟩,e⟩ := s (b.old i t) (b.fits i t) z
  rw [append_val] at u
  constructor
  · rw [u]
    exact ⟨_,_,_,h₁.add (b.labels t) g p,h₂.trans (q.weaken (b.size i t))⟩
  simp only [u,add g,mul_add]
  have c := a.cost
  have y := d.trans (append_time v w C x i p₁)
  unfold Balance.old
  omega


end
end FastLDMI.Orchard
