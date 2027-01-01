import FastLDMI.Amber.Frame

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


open Small.Code
def trial (v : Axis V) (M a : ℕ) (D J : Finset V) := do
  let n ← External.size v J
  let b ← active v J D
  let c ← lt M n
  let n₂ ← plus n n
  let n₄ ← plus n₂ n₂
  let a₂ ← plus a a
  let a₃ ← plus a₂ a
  let d ← lt a₃ n₄
  let e ← both b d
  both c e

theorem trial_val (v : Axis V) (M a : ℕ) (D J : Finset V) :
    (trial v M a D J).val ↔ Large M a D J := by
  simp only [trial,bind_val,External.size_val,both_val,Pulse.lt,plus,decide_eq_true_eq,active_val]
  constructor
  · rintro ⟨b,⟨j,g,t⟩,d⟩
    exact ⟨b,⟨j,mem_inter.mpr ⟨g,t⟩⟩,by omega⟩
  rintro ⟨b,⟨j,t⟩,d⟩
  exact ⟨b,⟨j,mem_inter.mp t⟩,by omega⟩

theorem trial_le (v : Axis V) (M a : ℕ) (D J : Finset V) :
    (trial v M a D J).time ≤ 100*(v.len+1) := by
  have := External.size_le v J
  have := active_le v J D
  simp only [trial,bind_time,Pulse.lt,plus,Grove.Code.both_time]
  omega

def pick (v : Axis V) (M a : ℕ) (D C : Finset V) (μ : V → V) (h : V) := do
  let i ← Sift.major v C μ h
  let J ← sub v C μ i
  let b ← trial v M a D J
  test b (fun _ => ref (some i)) (fun _ => ref none)

def Picked (M a : ℕ) (D C : Finset V) (μ : V → V) : Option V → Prop
  | none => ∀ i, ¬ Large M a D (part C μ i)
  | some i => Large M a D (part C μ i)

theorem pick_ok (v : Axis V) (M : ℕ) (D : Finset V) (b : C.card ≤ a) (μ : V → V) (h : V) :
    (pick v M a D C μ h).Ensures (Picked M a D C μ) (240*(v.len+1)) := by
  obtain ⟨u,t⟩ := Sift.major_ok v C μ h
  simp only [pick,Ensures,bind_val,bind_time,sub_val,trial_val,test_val,test_time,
    ref_val,ref_time,ite_self]
  generalize (Sift.major v C μ h).val = i at *
  refine ⟨?_,by have := sub_le v C μ i;have := trial_le v M a D (part C μ i);omega⟩
  split
  · assumption
  next g =>
    intro j u'
    by_cases w : i = j
    · exact g (w.symm ▸ u')
    have := other b u'.wide w
    have : (part C μ j).card ≤ (part C μ i).card := u j
    have := u'.wide
    omega


end
end FastLDMI.Amber
