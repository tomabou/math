import FastLDMI.Fir.Bill

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Fir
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

variable [DecidableEq K] {d₁ d₂ : Pulse (Vine.Roll V K)}

open Vine
variable {seed : Store V K} {job₀ job₁ : Pulse (Reply V K)}


def long (T : MM.Seed) (v : Axis V) (M a R : ℕ) (D : Finset V) (μ : V → V)
    (seed : Store V K) (w : Work V K) : Work V K :=
  fun E h q τ X => do
    let g ← Amber.lower T v M a D E h q τ X
    let r ← Pulse.fst g
    let Y ← Pulse.snd g
    let s ← Vine.write v w r τ Y
    let Z ← Pulse.fst s
    let rs ← Pulse.snd s
    River.run T v E M a R μ seed Z rs

theorem long_ok (w₀ : Plan kern K v M β R)
    (s : Contract v M R level (tariff β R) P Q D w) (seed : Store V K)
    (b : Old M R P Q D E h q L τ) (c : Fits M (level+1) D E)
    (n₀ : (E ∩ D).Nonempty) (u : M < E.card) (o : On P E L X₀.1) :
    Paid v M R (level+1) β P Q D E h q L τ X₀
      (long kern.thin v M E.card R D P.mate seed w E h q τ X₀) := by
  have z : Base M R P Q D E E h q L τ := ⟨b,⟨u,n₀,by omega⟩,Subset.rfl⟩
  obtain ⟨I,t,r,b₁,t₁⟩ := Amber.lower_ok w₀ z X₀
  have g := len w₀ E
  obtain ⟨y,Y,N,H,l₀,p,z₀,k,fix,sent,d,t₂⟩ :=
    Vine.printed w₀ s (c u n₀) g seed r o b₁
  rw [b.scope.raise.same] at k
  obtain ⟨e,t₃⟩ := River.run_ok (w₀.layout u.le) k d g
  have a : (long kern.thin v M E.card R D P.mate seed w E h q τ X₀).val = (y,Y) :=
    by simp only [long,bind_val,Pulse.fst,Pulse.snd];exact e
  rw [Paid,a]
  refine ⟨⟨N,H,fix,sent⟩,?_⟩
  refine Fir.sum w₀ b.root r.length t₁ t₂ t₃ ?_
  simp only [long,bind_val,bind_time,Pulse.fst,Pulse.snd]
  omega


end
end FastLDMI.Fir
