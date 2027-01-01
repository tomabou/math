import FastLDMI.Amber.Line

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


variable [DecidableEq K]
def step (v : Axis V) (M a : ℕ) (D : Finset V) (u : Walker V K) (C : Finset V) (h : V)
    (l : ℤ) (f : V → K) (b : Bed V K) (t : V → Twig V K) := do
  let o ← Sift.event v C h l f b
  let μ ← ref b.m
  let w ← pick v M a D C μ h
  jump v u C b t o w

def travel (v : Axis V) (M a : ℕ) (D : Finset V) : ℕ → Walker V K
  | 0 => fun _ _ _ => ref []
  | n+1 => fun C h τ => do
    let _ ← minus (n+1) 1
    Grove.Code.inspectTwig τ (fun _ => ref []) (fun _ _ => ref [])
      (step v M a D (travel v M a D n) C h)

theorem travel_ok (v : Axis V) (P Q : Input V K) (D E : Finset V)
    (p : 3 ≤ M) (n R : ℕ) :
    Success v M R P Q D E n (travel v M E.card D n) := by
  induction n with
  | zero =>
    intro C h q L τ g t
    have := g.big.size
    omega
  | succ n ih =>
    intro C h q L τ g t
    obtain ⟨l,f,x,B,rfl,w⟩ := g.frame p
    have c := g.big.size
    have b := pick_ok v M D (card_le_card g.sub) x.m h
    let r := 50*(v.len+1)+500*(v.len+1)*(C.card-1)
    have z : (step v M E.card D (travel v M E.card D n) C h l f x.toBed x.nodes).Ensures
        (Follows M R P Q D E C h q L (.fork l f x.toBed x.nodes))
        (14*(v.len+1)+1+(2+(240*(v.len+1)+1+r))) := by
      unfold step
      apply Pulse.fixed (Sift.event_val ..) (Sift.event_le ..)
      apply local_read
      apply b.then_do
      exact fun _ d => jump_ok w t ih d
    simp only [travel,Ensures,bind_val,bind_time,Grove.Code.twig_val,Small.Code.tag_time,minus]
    refine ⟨z.1,?_⟩
    have d : 500*(v.len+1)*(C.card-1) + 500*(v.len+1) = 500*(v.len+1)*C.card := by
      rw [← Nat.mul_succ, show (C.card-1).succ = C.card by omega]
    have z' := z.2
    unfold r at z'
    omega


end
end FastLDMI.Amber
