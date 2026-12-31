import NR53.WideLabReleaseMoves

/-! Use only the recovered labels and color bits to place all axes and certify the released package. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Restore
open Branched Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Branched.Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop
open Ledger.Masks
variable {σ : Script} {u u₀ : Grid F} {grades : ℕ → ℤ}

open Branched.Rescan.Period.Bound
variable {cap age : ℕ} {η : Spin.Structure (Fin m)} {j₀ : Fin m}
  {lit₀ : Fin m → Bool}

def labels (n r p : ℕ) (v : Addr) (l : Ordinary.Answer) : Restart.Labels :=
  ((n,p,r),v,v.2.1,l.2)

def submit (n r p : ℕ) (v : Addr) (l : Ordinary.Answer) (b : Flip.Board F)
    (σ : Script) (u : Grid F) : Request F :=
  (labels n r p v l,(b,σ.prices),σ.refreshed n u)

theorem locates {τ₀ : Reprice.Task (Ordinary.Name p S) n}
    (j : Branched.Names (Branched.layout τ₀) v)
    (k : Branched.Masks l J S) (f : ∀ i : Fin n, v.2.1 i.val = (Recording.label τ₀ i).val) :
    Locates (labels n r p v l) (Branched.layout τ₀) τ₀.place.toEmbedding := by
  refine ⟨rfl,rfl,rfl,j,k.2,fun _ _ => rfl,fun _ => rfl,?_⟩
  intro i
  change v.2.1 (Units τ₀ i).val = (gate τ₀ i).val
  rw [f,unit_label]

def Finalized (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J V : Selection p)
    (S : Selection r) (l : Ordinary.Answer) (y : Package F) (cap age : ℕ) :=
  ∃ (n : ℕ) (τ : Reprice.Task (Ordinary.Name p S) n)
      (α : Spin.Structure (Fin n)), ∃ q P₀ A₀ H,
    AlignedFile A w L J S l τ y α q P₀ A₀ H ∧ Restitch.Priority y.1 n ∧
      Visible (Branched.layout τ) V (rowBits n y.1.rows) cap age α

theorem finalize {z₀ : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}
    (z : Installed σ u (copy z₀).1 α q a A w L J l)
    (pos : Locates z₀.1 a f₀)
    (lit : ∀ j, z₀.2.1.1.2.1 (a.unit j).val = true)
    (gray : ∃ b, ∀ j : ↥S, z₀.2.1.1.2.1 (f₀ (.inr j,true)).val = b)
    (d : Visible a V (leafBits n z₀.2.1) cap age α)
    (good : Correct σ.1)
    (b : Deferred.Marks (σ.session n u) grades 0 σ.count α.zone (shades n z₀.2.1))
    (p : Script.Regular σ (shades n z₀.2.1) grades) :
    σ.Chains n u ∧ Finalized A w L J V S l (package (copy z₀)) cap age ∧
      (copy z₀).1.width ≤ n := by
  obtain ⟨m,τ,e,s,t⟩ := pos.place lit gray w J
  obtain ⟨f,q₀,γ,P₂,A₂,M,g,h,d'⟩ := z.restore s t d good b p
  exact ⟨f,⟨m,τ,γ,_,P₂,A₂,M,g,q₀,d'⟩, (sort_bound z₀.1.includeAt z₀.2.1.1.2.1 _).trans pos.size.le⟩

end NR53.Wedge.Spin.Deferred.Ledger.Restore
