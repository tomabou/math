import FastLDMI.Glen.Bill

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




variable [DecidableEq K]

def short (kern : MM.Kernels) (v : Axis V) (μ : V → V) (old new : V → ℤ)
    (D C : Finset V) (h : V) (q : V → ℤ) (τ : Twig V K) (X : Ink V K) := do
  let I ← meet v C D
  let x ← single v h q τ
  let n ← ref v.len
  let z ← Small.Code.go v I μ old new n C h q τ
  let Y ← paint v C (act kern v C I μ x z) X
  let y ← ref z.out
  Pulse.join y Y

theorem short_ok (w : Plan kern K v M β R) (b : C.card ≤ M) (p : Old M R P Q D C h q L τ)
    (n₀ : (C ∩ D).Nonempty) (X : Ink V K) :
    (short kern v P.mate P.pay Q.pay D C h q τ X).Ensures (Finished v M D P Q C h q L τ X)
      (1000000000 * (β * radius M C D)) := by
  apply Ensures.mono _ (max_cost w b p.root n₀)
  unfold short localBill
  apply Pulse.fixed (meet_val v C D) (meet_le ..)
  apply Pulse.fixed (single_val v h q τ) (single_le ..)
  apply local_read
  apply (Small.Code.trusted v _ _ _ _ _ _ p.localScope (card_le v C)).then_do
  intro z z₁
  apply (paint_ok (sends (localRate w b n₀) p n₀ z₁) v X).then_do
  rintro _ rfl
  apply local_read (m:=4)
  obtain ⟨N,k,tr⟩ := z₁
  refine ⟨⟨N,diagonal C z.rotation,⟨⟨k.forest,k.normal,k.above,?_⟩,Balance.lower_shift b _ _,
    stays_diag _ _,.small b p.localScope ⟨N,k,tr⟩⟩,Sent.by_move ..⟩,le_rfl⟩
  intro U _ _ e s
  exact (Isle.diag_sub s _).trans (k.rotated s)

theorem absent (w : Plan kern K v M β R) (p : Old M R P Q D C h q L τ)
    (t : ¬ (C ∩ D).Nonempty) (X : Ink V K) :
    (skip v h q τ X).Ensures (Finished v M D P Q C h q L τ X)
      (110 * (β * radius M C D)) := by
  have u : ∀ i ∈ C, Q.pay i = P.pay i := fun i b =>
    p.scope.fixed i b (fun d => t ⟨i,mem_inter.mpr ⟨b,d⟩⟩)
  exact (skip_ok p.scope.forest p.scope.clipped p.scope.raise u v M X).mono
    (by have := (w.basic p.root D).2.2;omega)


end
end FastLDMI.Glen
