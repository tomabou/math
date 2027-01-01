import FastLDMI.Spring.Apart

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Spring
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
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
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

open Small.Code


def cellStep (v : Axis V) (h : V) (f : V → K) (u : K) (i : V) (a : K) := do
  let b ← Pulse.equal v i h
  test b (fun _ => ref a) fun _ => do
    let t ← read f i
    let w ← fmul t u
    fadd a w

def rowStep (v : Axis V) (l : List V) (f : V → K) (o : Event V K) := do
  let h ← ref o.hub
  let g ← ref o.row
  let u ← read f h
  edit l f (cellStep v h g u)

theorem row_time (v : Axis V) (l : List V) (f : V → K) (o : Event V K) :
    (rowStep v l f o).time ≤ 11+l.length*35 := by
  have b (i a) : (cellStep v o.hub o.row (f o.hub) i a).time ≤ 19 := by
    simp only [cellStep,bind_time,test_time,ref_time,Pulse.equal,Pulse.read,fmul,fadd]
    split <;> decide
  simp only [rowStep,bind_val,bind_time,ref_time,ref_val,Pulse.read]
  have := edit_le b l f
  omega

theorem row_val (w : Shear.Legal E o) (v : Axis V) (f : V → K) :
    (rowStep v (listing v E) f o).val = f ᵥ* Veil.act o := by
  funext i
  simp only [rowStep,bind_val,ref_val,Pulse.read,edit_val (uniq ..)]
  have d : i ∈ listing v E ↔ i ∈ E := by rw [← List.mem_toFinset,toFin]
  simp only [d]
  change _ = (Matrix.of (fun _ : V => f) * Veil.act o) o.hub i
  rw [Crest.old_column _ _ _ w.on]
  simp only [Matrix.of_apply,cellStep,bind_val,test_val,Pulse.equal,Pulse.read,fmul,fadd,
    decide_eq_true_eq,ref_val]
  split
  · split <;>simp
  rename_i k
  have b : o.row i = 0 := by_contra fun z => k (w.scope (w.support _ z))
  simp [b]

theorem next_row (w : Shear.ListOK E r) (v : Axis V) (f : V → K) :
    (walk (rowStep v (listing v E)) f r).val = f ᵥ* Ridge.action false r := by
  induction r generalizing f with
  | nil => exact (vecMul_one _).symm
  | cons o r ih =>
    rw [walk]
    simp only [bind_val,ref_val]
    rw [ih (fun e z => w _ (.tail _ z)),row_val (w o (.head _)),down_cons,vecMul_vecMul]


end
end FastLDMI.Spring
