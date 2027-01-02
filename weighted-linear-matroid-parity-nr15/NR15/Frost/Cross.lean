import NR15.Frost.Forms

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}

def Represents (L : Set (Fin n)) (Q : Matrix (Fin n) (Fin n) F)
    (u : Fin n → Fin n → F) (C : Matrix (Fin n) (Fin n) F) :=
  ∀ i ∈ L, ∀ k ∈ L, Q i k = u i ⬝ᵥ C *ᵥ u k

theorem unfold_at (x : Represents L Q u₀ C)
    (r : Phys.Children Q root j L D₀ u₀ u₁) :
    Represents L Q u₁ (Uncut.change C (D₀.lift j)) := by
  intro i a k b
  rw [Uncut.apply_change,x _ a _ b,r.entry _ a,r.entry _ b]

theorem cross (a : Stable L u₀) (e : D₀.Inside s j L P₀)
    (r : Phys.Children Q root j L D₀ u₀ u₁) (x : Represents L Q u₁ C)
    (t : i ∈ L) (u : i' ∈ L) (m : D₀.pin i ≠ D₀.pin i') :
    C i i' = D₀.K i i' := by
  have p := e.child _ t
  have q := e.child _ u
  obtain ⟨w,f,r₁⟩ := (below a e r t).lift (r.trees _ p) (i:=i) rfl
  obtain ⟨y,g,r₂⟩ := (below a e r u).lift (r.trees _ q) (i:=i') rfl
  have d₁ := f.pairing g (M:=colsMap u₁) (A:=Q) (B:=C)
    (fun l b k c => by rw [colsMap_axis,colsMap_axis,x l (e.subset _ p b) _ (e.subset _ q c)])
  have d₂ := f.pairing g (M:=colsMap u₁) (A:=Q) (B:=D₀.K) (fun l b k c => by
    rw [colsMap_axis,colsMap_axis,r.cross l (e.subset _ p b) k (e.subset _ q c)
      (fun h => m ((Eq.symm b).trans (h.trans c)))])
  have v := d₁.symm.trans d₂
  rw [r₁,r₂,axis_dot,axis_dot] at v
  change C i ⬝ᵥ axis F i' = D₀.K i ⬝ᵥ axis F i' at v
  rwa [dot_axis,dot_axis] at v


end NR15.Frost
