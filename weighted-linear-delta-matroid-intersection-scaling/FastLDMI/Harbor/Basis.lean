import FastLDMI.River.Step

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


def On (P : Input V K) (C : Finset V) (L A : Matrix V V K) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span (inside C) e →
    A.submatrix e e = Table.inBasis (L.submatrix e e) (-(P.mat.submatrix e e))

theorem here (p : Forest P All x L) :
    On P univ L (Table.inBasis L (-P.mat)) := by
  intro U _ _ e s
  have u := p.unit (Span.all V)
  have y : Borderless (inside (univ : Finset V)) L := fun _ _ _ =>
    iff_of_true (mem_univ _) (mem_univ _)
  exact y.sub_basis s u _

theorem child (a₀ : On P C L A) (w : Surface P (inside C) b L)
    (h : V) : On P (part C b.m h) L A := by
  intro U _ _ e s
  let ι := (Subtype.val : Subtype (inside C) → V)
  let d : U → Subtype (inside C) := fun i => ⟨e i,(mem_part.mp (s.mem i)).1⟩
  have k : Span (fun i => b.m (ι i) = h) d := by
    refine ⟨fun u v q => s.inj (congrArg ι q),fun i => (mem_part.mp (s.mem i)).2,?_⟩
    intro i t
    obtain ⟨j,p⟩ := s.fill (ι i) (mem_part.mpr ⟨i.property,t⟩)
    exact ⟨j,Subtype.ext p⟩
  let c := Span.subtype (inside C)
  have g := congrArg (fun M : Matrix (Subtype (inside C)) (Subtype (inside C)) K =>
    M.submatrix d d) (a₀ c)
  exact g.trans (((w.localMap c).border h).sub_basis k (w.unit c) _)

theorem bridge_act (a : H = L*N⁻¹) (u : IsUnit L.det) (A : Matrix V V K) :
    Hᵀ * Table.inBasis L A * H = Table.inBasis N A := by
  have d : L⁻¹ * H = N⁻¹ := by rw [a,← Matrix.mul_assoc,nonsing_inv_mul _ u,Matrix.one_mul]
  rw [Table.inBasis,Table.inBasis,Matrix.mul_assoc _ _ H,Matrix.mul_assoc _ _ H,d,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,d]

theorem On.change (q : On P C L A) (s : Surface P (inside C) b L)
    (w : Rotates C L N H) (r : Q.mat = P.mat) :
    On Q C N (Hᵀ*A*H) := by
  intro U _ _ e d
  rw [w.1.1.right d,w.1.1.tr.left d,← transpose_submatrix,q d,r]
  exact bridge_act (w.2 d) (s.unit d) _


end
end FastLDMI.Harbor
