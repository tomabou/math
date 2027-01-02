import NR15.Crown.Supply

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crown

open NR15.Ridge
open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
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

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}
set_option maxHeartbeats 950000 in
theorem ascend (g : Dawn.Mask r f) (w : Eligible r τ e z v R T
    (transport D (transport r.change K)) M (D *ᵥ r.source))
    (d₀ : Internal r.child D) (c : Carries r.price (evalAt n z.1.1.1.2) D)
    (u : Preserves D r.side r.side)
    (s₀ : Sums (deck n z)) (v₀ : ∀ i, TrueDepth (piles n z i)) :
    let y := Dawn.out f z v R T e
    ∃ G N path L, Settled r τ z y.1 y.2 (transport D (transport r.change K)) G M N ∧
      Carries r.old (evalAt n y.1.1.1.1.2) (G*D*r.change) ∧
      Shown (Dawn.label r f z) y.1 (transport G (transport D (transport r.change K))) ∧
      Proven f z y.1 G path L r ∧ path.length ≤ T ∧
      (∃ z', Dawn.Foot (Dawn.label r f z) f (Dawn.lit f z v R T e) z' 1 G path ∧
        y.1 = unturn z' T e) ∧
      ∀ v', Supply r z (transport D (transport r.change K)) v' → ∀ m,
        Dawn.Visit (job f z v' R T e,m) (y.1,Dawn.recorded path m)
          (Dawn.total (job f z v R T e) path) := by
  obtain ⟨_,_,_,_,_,_,_,b,t⟩ := Dawn.start g w
  obtain ⟨G,N,l,h,o⟩ := Dawn.complete (Dawn.place g d₀ w.typed t b) t
  have a₁ := prepared_edges t _ h.result
  have k := t.safe.1
  have j := t.safe.2 _ h.result
  rw [b] at h
  have a := Dawn.lift h
  have z₀ := settle w a k (Dawn.safe g w h j)
  obtain ⟨L,h⟩ := prove w.fit o z₀.tape v₀ s₀
  exact ⟨G,N,l,L,z₀,reassemble w.fit d₀ c u a z₀.sides,a₁,h,o.length,⟨_,o,rfl⟩,
    fun v' b m => visit g w b m o⟩




end NR15.Crown
