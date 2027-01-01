import FastLDMI.Fir.Choose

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


/-- Explicit depth recursion. The guard is charged on every entry. -/
def work (kern : MM.Kernels) (v : Axis V) (M R : ℕ) (D : Finset V) (μ : V → V)
    (old new : V → ℤ) (seed : Store V K) : ℕ → Work V K
  | 0 => fun C h q τ X => do
    let _ ← Pulse.le 0 0
    choose kern v M D μ old new (fun _ _ => Glen.skip v) C h q τ X
  | level+1 => fun C h q τ X => do
    let _ ← Pulse.le (level+1) 0
    let _ ← minus (level+1) 1
    choose kern v M D μ old new (fun a => long kern.thin v M a R D μ seed
      (work kern v M R D μ old new seed level)) C h q τ X

theorem work_ok (w₀ : Plan kern K v M β R) (P Q : Input V K) (D : Finset V)
    (seed : Store V K) (level : ℕ) :
    Contract v M R level (tariff β R) P Q D
      (work kern v M R D P.mate P.pay Q.pay seed level) := by
  induction level with
  | zero =>
    intro C h q L τ X b c d
    have s := choose_ok (level:=0) (X₀:=X) w₀ b (fun _ _ => Glen.skip v)
      (fun t u => (u.not_ge (c.leaf w₀.large t)).elim)
    simp only [work,bind_time,bind_val,Pulse.le]
    exact ⟨s.1,by have := s.2;omega⟩
  | succ k ih =>
    intro C h q L τ X b c d
    have s := choose_ok (level:=k+1) (X₀:=X) w₀ b
      (fun a => long kern.thin v M a R D P.mate seed
        (work kern v M R D P.mate P.pay Q.pay seed k))
      (fun t u => long_ok w₀ ih seed b c t u d)
    simp only [work,bind_time,bind_val,Pulse.le,minus]
    exact ⟨s.1,by have := s.2;omega⟩

def solve (kern : MM.Kernels) (v : Axis V) (M R : ℕ) (D : Finset V)
    (μ : V → V) (old new : V → ℤ) (seed : Store V K) : Work V K :=
  fun C h q τ X => do
    let t ← plus R R
    let k ← plus t R
    work kern v M R D μ old new seed k C h q τ X

theorem solve_ok (w₀ : Plan kern K v M β R) (b : Old M R P Q D C h q L τ)
    (d : On P C L X₀.1) (seed : Store V K) :
    let u := solve kern v M R D P.mate P.pay Q.pay seed C h q τ X₀
    Finished v M D P Q C h q L τ X₀ u.val ∧
    (u.time:ℤ)+↑(900*(v.len+1):ℕ) ≤
      (tariff β R:ℤ)*debit M R (3*R) D C (tree h q τ) u.val.1 := by
  have s := work_ok w₀ P Q D seed (3*R) b (Fits.start M D (len w₀ C)) (X:=X₀) d
  simp only [solve,bind_val,bind_time,plus,show R+R+R = 3*R by omega]
  exact ⟨s.1,by have := s.2;omega⟩


end
end FastLDMI.Fir
