import NR15.Tier.UeCut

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
variable {F : Type} [Field F] [DecidableEq F] {r h n m l o j d W : ℕ}
  {T : Selection r}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}


open Branched.Rescan.Period
variable {z' : Cabinet F}


variable {K' : Matrix (Fin n) (Fin n) F}

variable {b' : ℕ} {book : Layout b' T n} {τ : Account n}

variable {w : Review.Data F}

variable {ν : Fin n → Prop} {V₁ V₂ : Matrix (Fin n) (Fin n) F}

open Branched.Reduce Branched.Reduce.Peel Branched.Restitch Phys.Bands
variable {I : Type} [Fintype I] {ν₀ : Reprice.Task I n}

open Phys.Reader.Collect.Splitter Postorder.Split.Pages Postorder.Split.Pages.Compressed
variable {L₀ : Roll.Layer F} {U : ℝ}

variable {y₀ : ι → Roll.Layer F} {x₀ : ι → Tableau F}
  {N₀ H₀ D₂ : ι → ℕ} [∀ i, NeZero (n₀ i)]

variable {N H : ℕ}

variable {z₀ : ι → Cabinet F} {u₀ : ι → Mem Bool} {l₀ m₀ : ι → Mem ℕ}
  {f₀ : ι → Mem ℤ} {d₀ : ι → ℕ}

open NR15.Root NR15.Flag Spin.Deferred.Nested

variable {b'' : ℕ} {allBook : Layout b'' (∅ : Selection 0) n}
  {rt f' : Fin n → Fin n}

variable {file' : Refill.File F} {t' : ℕ}

variable {p₀' : Pencil F} {S₀ : Outline F n} {Y₀' : (Fin n → F) →ₗ[F] (Fin n → F)}
  {V : Grid F}

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Release.Menu n} {H₀ : Set (Fin n)} {φ ξ : Fin n → Fin n}

open Spin.Deferred
variable {γ₀ ζ : Spin.Deferred.Upper (Fin n)} {τ₀ : Account n} {vs : Grid F} {cap : ℕ}

variable {k₀ : ℕ}
structure Under (m : Menu n) (τ : Account n) (φ : Fin n → Fin n) (X H₀ : Set (Fin n))
    (side : Fin n → Bool) : Prop where
  serves : Serves m τ.root X
  closed : ∀ i, τ.root i ∈ X ↔ i ∈ X
  approved : Approved m τ.root φ τ.base (signs side) X
  real : ∀ i j, m.pair j i → j ∉ H₀ ∧ i ∉ H₀
  cut : ∀ j l a, m.cut j l a → a.zone ⊆ H₀
  color : ∀ i, side (φ i) = side i
  partners : Refill.Partners X

theorem Under.hidden (t : Under m τ φ X H₀ side)
    (e : Matches (shifted m τ.base π) τ.root γ₀) :
    γ₀.hidden = γ₀.zone ∩ H₀ := by
  induction e with
  | empty => change ∅ = (∅ : Set (Fin n)) ∩ H₀; simp
  | pair h _ _ =>
    obtain ⟨u,v⟩ := t.real _ _ h
    ext i
    simp [Upper.hidden,Upper.zone]
    intro w
    rcases w with rfl | rfl <;> assumption
  | cut h _ _ =>
    obtain ⟨_,a,_⟩ := h
    exact (Set.inter_eq_self_of_subset_left (t.cut _ _ _ a)).symm
  | merge _ _ u v =>
    rw [Upper.hidden,u,v]; exact (Set.union_inter_distrib_right _ _ _).symm
  | rise _ t => exact t

structure Revived (m : Menu n) (τ : Account n) (φ : Fin n → Fin n)
    (X H₀ : Set (Fin n)) (d k : ℕ) (z : Cabinet F) (V : Grid F)
    (K J : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  task : Under m τ φ X H₀ (Branched.rowBits n d)
  width : (Repair.printed z).1 = (n,d)
  state : State n k z
  table : StageAt τ (fun _ => (0:Fin n)) z V K M
  origin : Uncut.change K M = J
  permit : Permit (shifted m τ.base (leafPrice n z)) τ.root X z

theorem Revived.source (u : Revived m τ φ X H₀ d k₀ z V K J M) :
    Observed.Source n d z :=
  tier_source u.table u.width u.state.layered u.state.sums

theorem Revived.parts (u : Revived m τ φ X H₀ d k₀ z V K J M) :
    ∃ γ P A₀ O,
      Printed (shifted m τ.base (leafPrice n z)) τ.root X z (Uncut.change K M) M γ P A₀ ∧
      Present X z K M γ A₀ O ∧ γ.hidden = X ∩ H₀ := by
  obtain ⟨Y,t⟩ := (rootbook u.table).shelfFamily
  obtain ⟨γ,P,A₀,a,_⟩ := u.permit.read u.table t
  exact ⟨_,_,_,_,a,a.present u.permit u.table,(u.task.hidden a.leaves).trans
    (congrArg (· ∩ H₀) a.zone)⟩

theorem Revived.approved (u : Revived m τ φ X H₀ d k₀ z V K J M) :
    Approved (shifted m τ.base (leafPrice n z)) τ.root φ (leafPrice n z) (Front.paint n z.1.1) X := by
  rw [color_of (x:=z) u.width]
  exact u.task.approved.shifted u.table.tolls.2

end NR53.Repair.Actual.Middle.Veil
