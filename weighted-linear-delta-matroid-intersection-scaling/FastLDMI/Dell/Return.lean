import FastLDMI.Dell.Make

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Dell
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {o' : Event V K} {ζ : Option (Event V K)}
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
variable {w : Work V K} {seed : Store V K} {p₁ p₂ : Pulse (Family V K)}

variable [DecidableEq K]


theorem paints (v : Axis V) (b : Forest Q All y N) :
    (paint v y.m (Table.inBasis N (-Q.mat))).val = y.B := by
  have e := b.toSurface.contact (Span.all V)
  simp only [submatrix_id_id,Function.comp_id] at e
  rw [paint_val]
  exact e.symm

theorem make_val (v : Axis V) (b : Converted M D P Q x (joined univ x (answers F Z₂)) L N)
    (d : A = Table.inBasis N (-Q.mat)) :
    (make v x F A).val = joined univ x (answers F Z₂) := by
  let y := joined univ x (answers F Z₂)
  subst A
  change Store.mk ⟨y.m,y.q,(paint v y.m (Table.inBasis N (-Q.mat))).val⟩ y.nodes = _
  rw [paints v b.repair.new]

theorem make_le (v : Axis V) (x : Store V K) (F : V → Store V K) (A : Matrix V V K) :
    (make v x F A).time ≤ 130*(v.len+1)^2 := by
  have m := gatherField_le v x.m F (fun y => ref y.m) (fun _ => rfl)
  have q := gatherField_le v x.m F (fun y => ref y.q) (fun _ => rfl)
  have t := gatherField_le v x.m F (fun y => ref y.nodes) (fun _ => rfl)
  have p := paint_le v (gatherField v x.m F (fun y => ref y.m)).val A
  simp only [make,bind_time,ref_time,ref_val,Grove.Code.assemble_time]
  nlinarith

def run (kern : MM.Kernels) (v : Axis V) (M R : ℕ) (D : Finset V)
    (μ : V → V) (old new : V → ℤ) (x : Store V K) (A : Matrix V V K) := do
  let p ← gather v (serve kern v M R D μ old new x) x A
  let F ← Pulse.fst p
  let Y ← Pulse.snd p
  let B ← Pulse.fst Y
  let y ← make v x F B
  Pulse.join y B

theorem run_le (kern : MM.Kernels) (v : Axis V) (M R : ℕ) (D : Finset V)
    (μ : V → V) (old new : V → ℤ) (x : Store V K) (A : Matrix V V K) :
    (run kern v M R D μ old new x A).time ≤
      (gather v (serve kern v M R D μ old new x) x A).time + 150*(v.len+1)^2 := by
  let p := gather v (serve kern v M R D μ old new x) x A
  have c := make_le v x p.val.1 p.val.2.1
  unfold p at c
  simp only [run,bind_time,Pulse.fst,Pulse.snd,Pulse.join]
  have : 1 ≤ (v.len+1)^2 := by exact one_le_pow₀ (by omega)
  omega


end
end FastLDMI.Dell
