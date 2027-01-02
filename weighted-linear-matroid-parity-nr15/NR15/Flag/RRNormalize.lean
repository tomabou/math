import NR15.Flag.RRMove
import NR15.Tier.SbParcel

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

theorem LotInput.sufficient (t : LotInput n d h z μ x labels mates inc X root f J C)
    (a : Extracted z μ X root J M α Y A) (u : Catalog X root f book)
    (pair : ∀ i ∈ X, R i i ∧ R i (f i))
    (heard : Kept (Listening R (↑(Review.revisedAt n
      (request n d h z μ x labels mates inc))) (orderTag n (bundle z μ)).Known)
      false 0 α (leafPrice n z) (evalAt n z.1.1.1.2) (Branched.signs (shade n z)) Y' A₀)
    (raw : RawAt α A₀ J) :
    Review.Sufficient (request n d h z μ x labels mates inc) book α C (rowBits n d) := by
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
