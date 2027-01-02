import NR15.Journal.Packet

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Journal

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


open NR15.Mouth NR15.Avenue
variable {P : Ridge.Layer n → Prop} {E : Finset ℕ} {r₀ : Stroke F n} {N R H D h : ℕ}
variable {K V J U : ℕ} {δ : ℝ}

variable {G : Matrix (Fin n) (Fin n) F} {z₀ z₁ : Glass F} {price : Mem ℤ}
  {A : Grid F} {Y : ℕ → Fin n → F}

open NR53.Front NR53.Phys NR15.Volume
variable {z z' z'' : Cabinet F} {m₀ m₁ m₂ : Mem ℕ}
 {ι : Type*} {T : ι → ℝ} {G₁ G₂ : Matrix (Fin n) (Fin n) F}

open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
variable {r₀₀ : Middle.Layer F n} {f₀ : Mem Bool} {v₀ v₁ : Grid F}
  {U₀ : Type} {τ : Reprice.Task U₀ n} {Q₀ : Fin n → Fin n}
  {M₀ M₁ : (Fin n → F) →ₗ[F] (Fin n → F)} {K₀ : Matrix (Fin n) (Fin n) F}
  {l₀ : List (Cabinet F)}


open Matrix
def packet (p : Scale) (n u l t H : ℕ) (z z' : Cabinet F) (m₀ : Mem ℕ) (A : Grid F) :
    Packet F := ((p,(u,l),t,H),((n,z),z',m₀),A)

theorem Story.apply (d₀ : 0 ≤ δ) (q : Story χ z z' m₀ L₁ G t)
    (g₀ : mass p (live (future (deck n z') L₁)) ≤ 2*p.2.2)
    (w₀ : Volume.End κ (deck n z') c L₂ χ (leafPrice n z') σ) (X : List (Fin n))
    (s₀ : Space p χ u l t H N h J) (e : Lists A u l Y) :
    Lists (applyTo (packet p n u l t H z z' m₀ A)) u l (fun j => G *ᵥ Y j) ∧
    PaidAt δ (packet p n u l t H z z' m₀ A)
      (Volume.rate δ N H * Volume.units p h κ X (deck n z) (deck n z') c σ L₁ L₂ J N u l t) := by
  obtain ⟨r₁,r₂⟩ := application d₀ (q.span g₀) w₀ X s₀ e
  refine ⟨r₁,?_,N,r₂⟩
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (Volume.rate_pos d₀ s₀.height N))
  apply Nat.cast_le.mpr
  change n ≤ _
  refine s₀.wide.trans ?_
  unfold Volume.units
  rw [mul_add,mul_one]
  omega

theorem PaidAt.mono {s : Packet F} {b₀ b₁ : ℝ} (e : PaidAt δ s b₀) (z : b₀ ≤ b₁) :
    PaidAt δ s b₁ :=
  ⟨e.1.trans z, e.2.imp fun _ y => y.imp fun _ g => g.mono z⟩


end NR15.Journal
