import FastLDMI.River.Cut

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.River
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
variable [DecidableEq K]


structure Rows (v : Axis V) (J C : Finset V) (Y X : Ink V K) : Prop where
  contact : ∀ i ∈ C, i ∉ J → Y.1 i = X.1 i
  trials : ∀ i ∈ deck v J C, Y.2 i = X.2 i

theorem rows_refl (v : Axis V) (J C : Finset V) (X : Ink V K) : Rows v J C X X :=
  ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem first (d : Rows v J C X₀ X₁) (s : I ⊆ C) : Rows v J I X₀ X₁ := by
  refine ⟨fun i t => d.contact i (s t),fun i t => d.trials i ?_⟩
  obtain ⟨a,b⟩ := in_deck.mp t
  exact in_deck.mpr ⟨a,b.trans_le (card_le_card s)⟩

theorem row_mul (a : A i = B i) (H : Matrix V V K) : (A*H) i = (B*H) i := by
  funext j; simp only [Matrix.mul_apply,a]

theorem row_before (p : Stays I H) (t : i ∉ I) (A : Matrix V V K) :
    (Hᵀ*A) i = A i := by
  have d : Hᵀ i = (1:Matrix V V K) i := by
    funext j; simp only [transpose_apply,p.2 t,Matrix.one_apply,eq_comm (a:=j) (b:=i)]
  rw [row_mul d,Matrix.one_mul]

theorem second (d : Rows v J C X₀ X₁) (s : J ⊆ I) (p : Stays I H) :
    Rows v I C (portion v I C H X₀) (move H X₁) := by
  constructor
  · intro i g h
    change (if i ∈ C\I then (X₀.1*H) i else X₀.1 i) = (Hᵀ*X₁.1*H) i
    rw [if_pos (mem_sdiff.mpr ⟨g,h⟩)]
    exact row_mul ((d.contact i g (fun a => h (s a))).trans (row_before p h X₁.1).symm) _
  intro i g
  have z := in_deck.mp g
  exact (if_pos g).trans (row_mul
    (d.trials i (in_deck.mpr ⟨(card_le_card s).trans z.1,z.2⟩)) _)


end
end FastLDMI.River
