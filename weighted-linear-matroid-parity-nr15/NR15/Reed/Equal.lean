import NR15.Reed.Compare

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reed


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}


open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}
variable {a a' : Fin n → Fin n} {h h' : Fin n → Pile F}
open NR53.Repair NR53.Repair.Actual.Forest Matrix NR15.Pine
variable {i₀ : Fin n}


theorem equal (a : Reel.Orderly n f) (b : Reel.Orderly n g)
    (af : Shape n f) (ag : Shape n g) (h : Preserves g f μ) (z : Preserves f g μ) :
    Reel.uncharged f μ f.1 = Reel.uncharged g μ g.1 := by
  ext j i
  let S := (Finset.range f.1).filter (active f μ i)
  have mem (k : ℕ) : k ∈ S ↔ k < f.1 ∧ active f μ i k := by simp [S]
  by_cases p : S.Nonempty
  · let k := S.max' p
    obtain ⟨u,c⟩ := (mem k).mp (S.max'_mem p)
    obtain ⟨l,v,w,e⟩ := h k u c.2
    have q := ag.shield v
    rw [← w.zone] at q
    have xf := inert a (i:=i) (μ:=μ) u le_rfl (fun r d a₀ m =>
      Nat.not_le_of_lt d (Finset.le_max' S r ((mem r).mpr ⟨a₀,m⟩))) j
    have xg : ∀ o, l+1 ≤ o → o < g.1 → ¬active g μ i o := by
      intro o d a₀ m
      obtain ⟨r,g₀,g₁,g₂⟩ := z o a₀ m.2
      have x : r ≤ k := Finset.le_max' S r ((mem r).mpr
        ⟨g₀,g₁.zone ▸ m.1,g₁.zone ▸ m.2⟩)
      have y := strict (f:=g) (i:=i) (k:=l) (l:=o) d (w.zone ▸ c.1)
      rw [← e i c.1,g₂ i m.1] at y
      exact Nat.not_le_of_lt y (more f i x)
    exact xf.trans ((paired_eval a b u v w c
      (paired_prefix a b j (af.shield u) q e c.2)).trans (inert b v le_rfl xg j).symm)
  have xf : ∀ o, 0 ≤ o → o < f.1 → ¬active f μ i o :=
    fun o _ d m => p ⟨o,(mem o).mpr ⟨d,m⟩⟩
  have xg : ∀ o, 0 ≤ o → o < g.1 → ¬active g μ i o := by
    intro o _ d m
    obtain ⟨r,v,w,_⟩ := z o d m.2
    exact xf r (Nat.zero_le _) v ⟨w.zone ▸ m.1,w.zone ▸ m.2⟩
  exact (inert a (Nat.zero_le _) le_rfl xf j).trans
    (inert b (Nat.zero_le _) le_rfl xg j).symm


end NR15.Reed
