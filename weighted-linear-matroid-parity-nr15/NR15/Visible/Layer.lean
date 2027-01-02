import NR15.Visible.Supplied
import NR15.Flag.RRSuffices
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r p h n m l o j d W : ℕ}
  {T : Selection r} {book : Layout p T n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ} {u : ι → Review.Data F}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {a : Fin n → Fin n} {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {u : Fin n → Fin n → F} {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}



open NR15.Flag.RT
variable {R : Fin n → Fin n → Prop} {Y' : FamilyOut F (Fin n)}

theorem LotInput.covered {Z₀ : Finset (Fin n)} (t : LotInput n d h z μ x labels mates inc X root f J C)
    (a : Extracted z μ X root J M α Y A) (u : Catalog X root f book)
    (pair : ∀ i ∈ X, R i i ∧ R i (f i))
    (heard : Kept (Listening R (↑Z₀) (orderTag n (bundle z μ)).Known)
      false 0 α (leafPrice n z) (evalAt n z.1.1.1.2) (Branched.signs (shade n z)) Y' A₀)
    (raw : RawAt α A₀ J) :
    Review.Supplied Z₀ (request n d h z μ x labels mates inc) book α C (rowBits n d) := by
  have b := u.aligned a.zone a.restricted_real
  have z₀ := u.twin t.twin
  have same : α.uniform (Branched.signs (shade n z)) := by
    rw [t.colors]
    exact Forest.uniform z₀ b.zone.subset b.closed
  have v := heard.adjust (π':=evalAt n x.2) (q:=evalAt n z.1.1.1.2) (t:=Branched.signs (shade n z))
    (Branched.sign_odd _) (fun i h => ⟨t.before _ (a.zone ▸ h),rfl,rfl⟩)
  obtain ⟨Q,Z,B,H,D,_,e,_,w,r,_⟩ := Retie.replay_heard v a.count (fees:=x.2)
    (fun _ => rfl) same silent_legal silent_blank
  have op := heard.clean.built
  have p := rawAt e.clean.built w
  rw [r,silent_entry op.operator op.confined.one] at p
  rw [t.colors] at e
  refine ⟨R,Q,Z,B,?_,e,?_⟩
  · intro k b c
    have q : book.leg (k,b) ∈ X := by rw [u.zone];exact ⟨_,rfl⟩
    obtain ⟨v,w⟩ := pair _ q
    rw [u.mate] at w
    cases b <;> cases c <;> first | exact v | exact w
  intro i j h
  have y := t.entries _ (a.zone ▸ (Structure.member h).1) _ (a.zone ▸ (Structure.member h).2)
      (a.keyed.local _ _ h)
  exact y.trans ((raw i j h).trans (p i j h))

end NR53.Repair.Actual.Middle.Veil

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR15.Flag.RT
variable {a₁ : Layout p₁ (∅ : Selection 0) n} {rel : Fin n → Fin n → Prop}

set_option maxHeartbeats 1000000 in
theorem JoinedAt.covered {Z₀ : Finset (Fin n)}
    (s₁ : JoinedAt n d b W solver (command n d b y buf) c τ φ y (active n y buf)
        X C M G D a₁ α β P E E₁ B p q O₁ M')
    (m : MiddleLayer n d N H b W c τ φ y X C M buf)
    (pair : ∀i∈X, rel i i ∧ rel i (φ i))
    (v : ∃ Y A, Kept (Listening rel (↑Z₀)
        (orderTag n (bundle y (active n y buf))).Known) false 0 α (leafPrice n y)
        (evalAt n y.1.1.1.2) (Branched.signs (shade n y)) Y A ∧ RawAt α A (Uncut.change C M)) :
    Review.Supplied Z₀ (command n d b y buf) a₁ α
      (ambient X (currentPin n y) (Uncut.change C M)) (rowBits n d) := by
  obtain ⟨Y,A,k,g⟩ := v
  have u := m.order
  unfold Authorized at u
  dsimp only at u
  exact u.lot.covered s₁.extracted s₁.posting.real pair k g

end Pinnacle
end NR53.Repair.Actual.Middle.Veil
