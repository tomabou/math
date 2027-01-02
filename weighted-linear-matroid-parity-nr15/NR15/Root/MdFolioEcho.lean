import NR15.Root.MdFolioSeed
import NR15.Tier.YyEcho
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Thaw.Fast
open Matrix Finset Module Skew Substitute Substitute.Pool Wedge.Recover
open NR53.Recovery NR53.Branched
open NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Recovery.Mid.Fir
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n k v : ℕ} {δ : ℝ} {J : Type*} {T : J → ℝ}
  {B : Base V n} {D : V → Act F n} {d : Desk F} {u : Supply F}
  {Γ : V → Upper (Fin n)} {O : V → FamilyOut F (Fin n)}
  {U : V → Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {root : Fin n → Fin n} {s : Fin n → Bool}
  {solver : Book.Solver F} {C : ℕ}

open NR53.Recovery.Mid.Fir.Fast NR15.Tier.Track
variable {O₀ : V → FamilyOut F (Fin n)}
  {Q : V → Tagged F (Fin n) (Fin n)} {Δ : Finset (Fin n)}
  {b : Wedge.Ext F (Fin n → F)} {S : Set V}
  {w : V → Fin u.1.2.1} {m t : V → ℕ}

variable {x : NR53.Recovery.Mid.Fir.Fast.Deck F} {h : Kit n u}



variable {R₀ : V → Set (Fin n) → Prop}

open NR53.Phys.Reader.Collect.Balance NR53.Postorder.Split.Pages.Compressed
open NR53.Recovery.Mid.Fir.Fast.Segments
variable {M : Mem (Front.Pile F)} {j : ℕ}


set_option maxHeartbeats 1200000 in
theorem seedEcho [NeZero n] {c : Upper (Fin n)} {ρ : Fin n → Fin n}
    {π f : Fin n → ℤ} {s₀ : Fin n → Bool} {P : FamilyOut F (Fin n)}
    {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
    (a : Seeded n u c root ρ π f s₀ P A₀)
    (c₀ : Closing d (.refl _) B D k s H)
    (b : ∀ g, (Γ g).zone = B.area g)
    (q : ∀ g, Anchored n (R₀ g) u root (Γ g) (B.axis g) B.side (B.price g) (O g) (U g))
    (r : Uses n u.1.2 M) (l : Bounded M n j)
    (small : Phys.Bands.Compact n u.2.1 u.1.2)
    (e : 0 < δ) (ok : Book.Double.Solves δ solver C) :
    let x := ((skin u,M),d)
    let y := expose solver x
    (∃ b, Every (offers B D Γ U O) Set.univ (chosen n y) b ∧ vac (H.C b) ≠ 0) ∧
      Global (orderTag n u.1.2) π (chosen n y) ∧
      (∀ g, R₀ g (chosen n y)) ∧
      (ends u).1 ≤ 4*(shade n u).card + 2 ∧
      Licensed δ solver C x (time δ n u.1.2.1 (shade n u).card k (tally s)
        (Fintype.card V) j (ends u).1 (chosen n y).card) := by
  have h : Arrival n u d B D Γ U O k s H root := ⟨a.prepared,c₀,b,fun g => (q g).fragment⟩

  obtain ⟨_,t⟩ := a.upper
  have g := certified t a.length small
  have shape := columns t a.length
  have pl := placed h.wake.plan g r shape
  have width := Segments.size g a.width
  obtain ⟨res,z,kept,f⟩ := servedEcho h q pl e ok
  rw [a.prices] at z
  refine ⟨res,z,kept,width,⟨j,?_,?_⟩,?_,⟨_,f,le_max_right _ _⟩⟩
  · change Bounded M u.1.1 j
    rw [a.width]
    exact l
  · change batchTime u.1.1 u.1.2.1 (shade u.1.1 u).card j ≤ _
    rw [a.width]
    exact le_max_left _ _
  change (ends (skin u)).1 ≤ 4*(shade u.1.1 u).card + 2
  rw [ends_skin,a.width]
  exact width

end NR53.Wedge.Spin.Deferred.Thaw.Fast

