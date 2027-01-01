import FastLDMI.Orchard.Scan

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


def omitIndex (v : Axis V) (G : Finset V) (i : V) := mask v fun j => do
  let a ← bit G j
  let b ← equal v j i
  let c ← Pulse.neg b
  both a c

theorem omit_val (v : Axis V) (G : Finset V) (i : V) :
    (omitIndex v G i).val = G.erase i := by
  ext j
  simp only [omitIndex,mask_val,Axis.mem_bits,bind_val,both_val,Pulse.neg_val,bit,equal,
    mem_erase,decide_eq_true_eq]
  tauto

theorem omit_le (v : Axis V) (G : Finset V) (i : V) :
    (omitIndex v G i).time ≤ 24*(v.len+1) := by
  refine (mask_le v (n:=20) ?_).trans (by omega)
  intro j
  simp only [bind_time,equal,bit,Grove.Code.both_time,Pulse.neg,test_time,ref_time,ite_self]
  decide

def siblings (C : Finset V) (μ : V → V) : Option V → Finset V
  | none => sons C μ
  | some i => (sons C μ).erase i

def select (v : Axis V) (C : Finset V) (μ : V → V) (a : Option V) := do
  let G ← Small.Code.roots v C μ
  Pulse.cases a (fun _ => ref G) (omitIndex v G)

theorem select_ok (v : Axis V) (C : Finset V) (μ : V → V) (a : Option V) :
    (select v C μ a).Ensures (fun G => G = siblings C μ a) (60*(v.len+1)) := by
  have t := Small.Code.roots_le v C μ
  cases a with
  | none =>
    simp only [select,Ensures,bind_val,bind_time,Small.Code.roots_val,Pulse.cases,
      ref_val,ref_time,siblings,true_and]
    omega
  | some i =>
    have := omit_le v (sons C μ) i
    simp only [select,Ensures,bind_val,bind_time,Small.Code.roots_val,Pulse.cases,
      omit_val,siblings,true_and]
    omega

def side (v : Axis V) (w : Work V K) (C : Finset V) (x : Store V K)
    (a : Option V) (X : Ink V K) := do
  let μ ← ref x.m
  let G ← select v C μ a
  list v w C x X G

theorem side_ok (s : Contract v M R level rate P Q D w)
    (a : Ready M R level P Q D C x B (siblings C x.m a₀) n X₀) :
    Row v M R level rate P Q D C x B (siblings C x.m a₀) n X₀
      (side v w C x a₀ X₀) (130*(v.len+1)) := by
  have k := select_ok v C x.m a₀
  refine (list_ok s a).replace (m:=60*(v.len+1)+3) ?_ ?_ (by omega)
  · rw [side,bind_val,ref_val,bind_val,k.1]
  rw [side,bind_time,ref_time,ref_val,bind_time,k.1]
  have := k.2
  omega


end
end FastLDMI.Orchard
