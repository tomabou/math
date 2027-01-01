import FastLDMI.Glen.Route

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Glen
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




abbrev Reply (V K : Type) := Store V K × Ink V K

def Finished (v : Axis V) (M : ℕ) (D : Finset V) (P Q : Input V K) (C : Finset V) (h : V) (q : V → ℤ)
    (L : Matrix V V K) (τ : Twig V K) (X : Ink V K) (u : Reply V K) :=
  ∃ N H, Fixed M D P Q C h q L τ u.1 N H ∧ Sent v C.card H X u.2

theorem Finished.funded {u : Reply V K} (g : Finished v M D P Q C h q L τ X₀ u)
    (R : ℕ) (D : Finset V) : 0 ≤ Balance.net M R D C (tree h q τ) u.1 := by
  obtain ⟨N,H,f,_⟩ := g
  exact Balance.funded f.shift R D

def meet (v : Axis V) (C D : Finset V) := mask v fun i => do
    let b ← bit C i
    let c ← bit D i
    both b c

theorem meet_val (v : Axis V) (C D : Finset V) : (meet v C D).val = C ∩ D := by
  ext i
  simp [meet,mask_val,Axis.mem_bits,bit,both_val]

theorem meet_le (v : Axis V) (C D : Finset V) : (meet v C D).time ≤ 20*(v.len+1) := by
  refine (mask_le v (n:=11) ?_).trans (by omega)
  intro i
  simp only [bind_time,bit,Grove.Code.both_time];decide

/-- Two constant arrays and a shared zero row, with no dense identity allocation. -/
def single (v : Axis V) (h : V) (q : V → ℤ) (τ : Twig V K) := do
  let m ← tab v fun _ => ref h
  let a ← tab v fun _ => ref τ
  let Z ← Small.Code.zeroes v K
  Grove.Code.assemble m q Z a

theorem single_val (v : Axis V) (h : V) (q : V → ℤ) (τ : Twig V K) :
    (single v h q τ).val = tree h q τ := rfl

theorem single_le (v : Axis V) (h : V) (q : V → ℤ) (τ : Twig V K) :
    (single v h q τ).time ≤ 50*(v.len+1) := by
  unfold single
  simp only [bind_time,Grove.Code.assemble_time]
  have := Small.Code.zeroes_le v K
  have := tab_le v (p:=fun _ => ref h) (n:=1) (fun _ => le_rfl)
  have := tab_le v (p:=fun _ => ref τ) (n:=1) (fun _ => le_rfl)
  omega

def skip (v : Axis V) (h : V) (q : V → ℤ) (τ : Twig V K) (X : Ink V K) := do
  let y ← single v h q τ
  Pulse.join y X

theorem skip_ok (g : Forest P (inside C) (tree h q τ) L)
    (b : Tier.Clipped (Fintype.card V+1) .empty (inside C) h τ)
    (a : Raise P Q (inside C)) (d : ∀ i ∈ C, Q.pay i = P.pay i)
    (v : Axis V) (M : ℕ) (X : Ink V K) :
    (skip v h q τ X).Ensures (Finished v M D P Q C h q L τ X) (55*(v.len+1)) := by
  have t : Same (inside C) P Q :=
    ⟨fun _ _ => by rw [a.same],fun i s => d i s,fun _ _ _ _ => by rw [a.mat]⟩
  apply Ensures.mono (n:=50*(v.len+1)+1+4) _ (by omega)
  apply Pulse.fixed (single_val v h q τ) (single_le ..)
  refine ⟨⟨L,1,⟨⟨t.forest g,tree_normal b,?_,?_⟩,Meter.Shift.refl _ _,stays_one,.skip⟩,
    Sent.refl ..⟩,le_rfl⟩
  · intro U _ _ e s
    exact Bounds.refl (g.unit s) q le_rfl (a.nonneg s)
  intro U _ _ e s
  exact (Matrix.submatrix_one _ s.inj).trans (mul_nonsing_inv _ (g.unit s)).symm


end
end FastLDMI.Glen
