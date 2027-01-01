import FastLDMI.Harbor.Basis

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Harbor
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


/-- The first n trial slots are available as local workspace. -/
structure Sent (v : Axis V) (n : ℕ) (H : Matrix V V K) (X Y : Ink V K) : Prop where
  table : Y.1 = Hᵀ*X.1*H
  row : ∀ i, n ≤ place v i → Y.2 i = (X.2*H) i

namespace Sent

theorem by_move (v : Axis V) (n : ℕ) (H : Matrix V V K) (X : Ink V K) :
    Sent v n H X (move H X) := ⟨rfl,fun _ _ => rfl⟩

theorem refl (v : Axis V) (n : ℕ) (X : Ink V K) : Sent v n 1 X X := by
  simpa only [move_id] using by_move v n (1:Matrix V V K) X

theorem weaken (a : Sent v n H X₀ X₁) (d : n ≤ m) : Sent v m H X₀ X₁ :=
  ⟨a.table,fun i w => a.row i (d.trans w)⟩

theorem trans (a : Sent v n H X₀ X₁) (b : Sent v n H₁ X₁ X₂) :
    Sent v n (H*H₁) X₀ X₂ := by
  constructor
  · rw [b.table,a.table,transpose_mul];simp only [Matrix.mul_assoc]
  intro i d
  rw [b.row i d,River.row_mul (a.row i d),Matrix.mul_assoc]

end Sent

theorem unaffected (t : Stays J H) (z : Disjoint C J) (g : i ∈ C) (d : j ∈ C) :
    (Hᵀ*A*H) i j = A i j := by
  rw [Crest.on_right t (disjoint_left.mp z d),River.row_before t (disjoint_left.mp z g)]

theorem On.keep (a : On P C L A) (t : Stays J H) (z : Disjoint C J) : On P C L (Hᵀ*A*H) := by
  intro U _ _ e s
  rw [← a s]
  ext i j
  exact unaffected t z (s.mem i) (s.mem j)

theorem On.sent (a : On P C L X₀.1) (b₀ : Sent v n H X₀ X₁)
    (t : Stays J H) (z : Disjoint C J) : On P C L X₁.1 := by
  rw [b₀.table];exact a.keep t z

theorem On.inlet (a : On Q C (blockMap x.m Y₂) A)
    (w : Children n P Q C x B S Y₂)
    (i₀ : ∀ i ∈ J, ∀ j ∈ J, x.m i = x.m j) :
    Inlet C J x S A := by
  refine ⟨i₀,?_⟩
  intro i g _ j r d
  let s := Span.subtype (inside C)
  have q := congrFun (congrFun (w.middle_sub s) ⟨i,g⟩) ⟨j,r⟩
  have b := congrFun (congrFun (a s) ⟨i,g⟩) ⟨j,r⟩
  exact b.trans ((if_neg d).symm.trans q.symm)


end
end FastLDMI.Harbor
