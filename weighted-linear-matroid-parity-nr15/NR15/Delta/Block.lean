import NR15.Shore.Advance
import NR15.Tier.YaMerge
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}

open NR53.Phys.Reader NR53.Repair.Actual.Forest
variable [NeZero n] {z : Cabinet F} {D : Tableau F} {r₀ p₀ h₀ : ℕ}
  {J : Selection p₀} {S : Selection r₀} {T : Mat F r₀ p₀}
  {τ : Reprice.Task (Ordinary.Name p₀ S) n} {c : Fin p₀ → ℤ}
  {L : Prices r₀ h₀} {l₀ : Ordinary.Answer} {v : Addr}


open NR53.Wedge.Spin.Fold NR53.Branched.Reduce.Peel NR53.Repair
variable {mp : Mem (ℕ × F × F)} {μ₀ : Fin n → Fin n} {xs : List (Slip F (Fin n))}
  {Z : Matrix (Fin n) (Fin n) F}

open NR53.Skew NR15.Filtered
variable {I J₀ : ℕ → Prop}


theorem Coupled.turn (u : Coupled n f g k l) (x : Reel.Orderly n f) (y : Reel.Orderly n g) :
    Reel.step n f k = Reel.step n g l := by
  ext i j
  by_cases m : i ∈ P k
  · have w := u.pin m
    have a : Old.pin n f k = Old.pin n g l := by simp only [Old.pin,w]
    have e : f.2.2 k i.val = g.2.2 l i.val := by
      have q := congrArg (fun z : Entry F => z.2.2) (u.data i m)
      simp only [item,w,sub_left_inj] at q
      exact q
    have h : (orderTag n f).col k i = (orderTag n g).col l i :=
      (rectangle_in f.2.2 u.left i.isLt).trans
        (e.trans (rectangle_in g.2.2 u.right i.isLt).symm)
    simp only [Reel.step,Old.delta,changeAt,Matrix.add_apply,Matrix.vecMulVec_apply,Wedge.offset,a,h]
  rw [(x.localAt k u.left).outer (Or.inl m),(y.localAt l u.right).outer (Or.inl (u.mem.not.mp m))]

theorem Coupled.flip (u : Coupled n f g k l) : Coupled n g f l k :=
  ⟨u.right,u.left,u.area.symm,fun _ w => (u.count _ (u.mem.mpr w)).symm,
    fun _ w => (u.data _ (u.mem.mpr w)).symm⟩

theorem ordered_product (x : Reel.Orderly n f) (y : Reel.Orderly n g)
    (v : Pine.Shape n f)
    (u : ∀ k < U, I k → ∃ l, J₀ l ∧ Coupled n f g k l)
    (w : ∀ l < V, J₀ l → ∃ k, I k ∧ Coupled n f g k l) :
    chain (Reel.step n f) I U = chain (Reel.step n g) J₀ V := by
  apply Filtered.reorder (R:=Coupled n f g)
  · intro k e p
    obtain ⟨l,b,q⟩ := u k e p
    exact ⟨l,q.right,b,q⟩
  · intro l e p
    obtain ⟨k,b,q⟩ := w l e p
    exact ⟨k,q.left,b,q⟩
  · exact fun _ _ c => c.turn x y
  · intro k l t a b
    obtain ⟨i,m,_⟩ := v.named _ a.left
    exact unique (a.mem.mp m) (b.mem.mp m) ((a.count i m).symm.trans (b.count i m))
  · intro k l t a b
    obtain ⟨i,m,_⟩ := v.named _ a.left
    have d := b.mem.mpr (a.mem.mp m)
    exact unique m d ((a.count i m).trans (b.count i d).symm)
  intro k l s t a b h g
  apply (y.localAt l a.right).comm (y.localAt t b.right)
  apply Set.disjoint_left.mpr
  intro i e u
  exact Nat.lt_asymm g ((parallel b a u e).mp h)


end NR15.Root.High.Logbook
