import FastLDMI.Amber.Road

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Amber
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


abbrev Walker (V K : Type) :=
  Finset V → V → Twig V K → Pulse (List (Event V K))

def Follows (M R : ℕ) (P Q : Input V K) (D E C : Finset V) (h : V) (q : V → ℤ)
    (L : Matrix V V K) (τ : Twig V K) (r : List (Event V K)) :=
  ∃ I t, Road M R P Q D E C h q L τ r I t

def Success (v : Axis V) (M R : ℕ) (P Q : Input V K) (D E : Finset V)
    (n : ℕ) (u : Walker V K) :=
  ∀ {C h q L τ}, Base M R P Q D E C h q L τ → C.card ≤ n →
    (u C h τ).Ensures (Follows M R P Q D E C h q L τ) (500*(v.len+1)*C.card)

def jump (v : Axis V) (u : Walker V K) (C : Finset V) (b : Bed V K) (a : V → Twig V K)
    (o : Event V K) (w : Option V) :=
  Pulse.cases w (fun _ => do
    let r ← ref ([] : List (Event V K))
    Pulse.cons o r)
  fun i => do
    let μ ← ref b.m
    let J ← Small.Code.sub v C μ i
    let y ← Pulse.read a i
    let r ← u J i y
    Pulse.cons o r

theorem jump_ok {u : Walker V K}
    (w : Frame M R P Q D E C h q L l f x B) (e : C.card ≤ n+1)
    (z : Success v M R P Q D E n u) (d : Picked M E.card D C x.m a₀) :
    (jump v u C x.toBed x.nodes (stamp C h l f x.toBed) a₀).Ensures
      (Follows M R P Q D E C h q L (.fork l f x.toBed x.nodes))
      (50*(v.len+1)+500*(v.len+1)*(C.card-1)) := by
  cases a₀ with
  | none =>
    refine ⟨⟨C,_,.stop w d⟩,?_⟩
    change 10 ≤ _
    omega
  | some i =>
    change Large M E.card D (part C x.m i) at d
    have c := Small.decrease w.branch i
    have c' : (part C x.m i).card ≤ C.card-1 := by omega
    obtain ⟨⟨I,t,p⟩,b⟩ := z (w.next d) (by omega)
    refine ⟨⟨I,released M D C h q l f x+t,?_⟩,?_⟩
    · simp only [jump,Pulse.cases,bind_val,ref_val,Small.Code.sub_val,Pulse.read,Pulse.cons]
      exact Road.down w p
    simp only [jump,Pulse.cases,bind_time,bind_val,ref_val,ref_time,Pulse.read,
      Small.Code.sub_val,Pulse.cons]
    have := Small.Code.sub_le v C x.m i
    have := b.trans (Nat.mul_le_mul_left _ c')
    omega


end
end FastLDMI.Amber
