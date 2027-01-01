import FastLDMI.Window.Cells.Node

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Cells
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
open Recode
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K] {v : Axis V}
  {C D H : Finset V} {m : V → V} {h i j : V}
  {P : Arbor.Input V K} {x y : Store V K} {a : V → Twig V K}
  {L M A B R J : Matrix V V K} {b : Bed V K} {t : Twig V K}
  {k n N : ℕ} {f : V → K} {l : ℤ} {q : V → ℤ}

def install (v : Axis V) (x : Store V K) :=
  let p := forest v univ x
  let b := copyBed v x.toBed
  (⟨⟨b.value,p.value.nodes⟩,
    p.cost+b.cost+steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .write,.write]⟩ : Result (Store V K))

theorem install_ok (v : Axis V) (u : Recode.Ready P All n x L) :
    (install v x).value.toBed = x.toBed ∧
    Recode.Ready P All n (install v x).value L ∧
    (install v x).cost ≤ 4500*(v.len+1)^2 := by
  have a : (fun x : V => x ∈ (univ : Finset V)) = All :=
    funext fun _ => propext (iff_of_true (mem_univ _) trivial)
  have q := u
  rw [←a] at q
  obtain ⟨e,g⟩ := forest_ok v q
  obtain ⟨b,c⟩ := copyBed_ok v x.toBed
  refine ⟨b,?_,?_⟩
  · simp only [install,b]
    rw [←a]
    exact e
  change (forest v univ x).cost+(copyBed v x.toBed).cost+32 ≤ _
  rw [card_univ,←v.length_eq] at g
  ring_nf at c g ⊢
  omega

variable [Fintype U] [DecidableEq U] {e : U → V} {g : V → U}

theorem matrix_back (u : Recode.Zone (· ∈ C) e g) (X : Matrix U U K) :
    (X.submatrix g g).submatrix e e = X := by
  ext i j; simp [u.right]

theorem bed_back (u : Recode.Zone (· ∈ C) e g) (B : Bed U K) :
    bed e g (bed g e B) = B := by
  have h : g ∘ e = id := funext u.right
  unfold bed
  simp only [Matrix.submatrix_submatrix,h]
  congr 1
  · funext i; simp [u.right]
  · funext i; simp [u.right]
  all_goals rfl

theorem twig_back (u : Recode.Zone (· ∈ C) e g) (t : Twig U K) :
    twig e g (twig g e t) = t := by
  induction t with
  | point => rfl
  | pair L J => rw [twig,twig,matrix_back u,matrix_back u]
  | fork l f b a ih =>
    rw [twig,twig,bed_back u]
    congr 1
    · funext i;simp [u.right]
    funext i;rw [u.right,ih]

end Cells

end
end FastLDMI.Gliding
