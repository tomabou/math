import NR15.Tier.TrLeap
import NR15.Tier.TuPoints
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

variable {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
local notation "r₀" => Old.replay τ y H₀
local notation "u₀" => Route.columns r₀ o b
local notation "k₀" => onChildren (Route.owner r₀ (o+b)) (Route.contact r₀ o)

local notation "d₀" => Route.delay r₀ o b
local notation "J₀" => Uncut.change (adjusted s d₀ k₀ u₀) (Route.basis r₀ o)
open Skew.Hubs Phys.Reader.Collect Roll
variable {U H : Type} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}

variable {t : ℤ}
local notation "L₀" => Route.now r₀ o b
local notation "a₀" => Route.price r₀ o s
local notation "D₀" => exiting G s u₀
local notation "P₁" => Route.price r₀ (o+b)
local notation "Δ" => slack y.rows π init

local notation "q₀" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst z))))
local notation "Lx" => Route.zone r₀ o
local notation "old" => Route.owner r₀ o
local notation "P₀₀" => Route.price r₀ o
local notation "K₀" => adjusted s d₀ k₀ u₀
variable {w : Look A z P₀}


namespace March
open NR15.Chamber Chamber.Pulse NR15.Small.Screen.Dual NR15.Petal Phys.Bands
set_option maxHeartbeats 900000

variable {h : Fin n} {t₀ : ℤ} {cap goal e : ℕ}
  {origin out : Cabinet F} {σ : Option (Fin n × Fin n)}
  {cards : Fin n → Agenda F} {pairs : Fin n → Fin n × Fin n}
  {N : Matrix (Fin n) (Fin n) F} {V : Desk.Work F}
  {lib : Vault.Library F} {I : Small.Screen.Dual.View F}
  {probe : ℕ → Fin n → F}

local notation "dates" => Desk.Clock.count (Desk.times V)
local notation "times" => Prod.snd (Desk.times V)
local notation "fee" => Desk.atTime V
local notation "now" => t₀+(e:ℤ)
local notation "left" => leftTime origin
local notation "long" => elapsed z
local notation "center₀" => center s u₀
local notation "post" => Wedge.home A s

local notation "c₀" => rowBits n (Refill.File.rows y)
local notation "bo" => leftTime origin + 1
local notation "cursor" => Current τ y π init H₀ o b s A z P₀
local notation "launch₀" => Desk.plan lib I (Fin.val h) cap

local notation "wing" => Wing τ y π init H₀ o b s origin t₀ h G V cards pairs σ

variable {B₁ : Vault.Box F}
local notation "image₀" => Saw I z k (K₀) J G center₀ probe

local notation "packet" => Packed τ y π init H₀ o b s

open NR15.TwinTree
local notation "stage₀" => Current τ y π init H₀ o b s A z P₀ G t


def released (d : Fin n → ℤ) (t : ℤ) := univ.filter (fun i => d i ≤ t)

theorem in_released : i ∈ released d t ↔ d i ≤ t := by simp [released]

theorem released_mono (d : Fin n → ℤ) : Monotone (released d) :=
  fun _ _ e _ v => in_released.mpr ((in_released.mp v).trans e)

theorem companion {α : Spin.Structure (Fin n)}
    (u : Built r α π p σ' T A₀) (e : i ∈ α.zone) : ∃ j, i ≠ j ∧ α.together i j := by
  induction u with
  | void => exact e.elim
  | @pair a b _ _ _ h _ _ =>
    rcases e with rfl|rfl
    · exact ⟨a,h.symm,.inl rfl,.inr rfl⟩
    exact ⟨b,h,.inr rfl,.inl rfl⟩
  | merge _ _ _ l r =>
    rcases e with a|b
    · obtain ⟨j,g,v⟩ := l a;exact ⟨j,g,.inl v⟩
    obtain ⟨j,g,v⟩ := r b;exact ⟨j,g,.inr v⟩
  | raise _ _ _ _ _ _ _ _ _ l =>
    obtain ⟨j,g,v⟩ := l e;exact ⟨j,g,Spin.Structure.member v⟩
  | adjust _ _ _ f => exact f e

theorem Current.other (u : stage₀) (i : Fin n) :
    ∃ j, i ≠ j ∧ A.ofAxis i = A.ofAxis j := by
  obtain ⟨_,v,_⟩ := u.during.basis
  obtain ⟨_,m,l⟩ := verify u.during.state (Phys.Reader.binary τ) v u.during.past.depth
  obtain ⟨_,_,_,q,_⟩ := m.saved
  obtain ⟨j,e,z⟩ := companion (i:=i) q.clean.built (by rw [m.full];exact Set.mem_univ _)
  exact ⟨j,e,(l i j).mp z⟩

theorem Current.still (u : stage₀) (w : Look A z P₀) : Still w (released d₀ t) := by
  have q := u.during.frame
  have m := u.during.leg.formation.joined
  intro i e
  exact (actual_tight B z.1.1 q.price).dark q.linked.whole
    (q.contacts.isolated (q.isolated m.separated m.initial)) w.guide
    (lt_of_not_ge (mt in_released.mpr e))

theorem Current.size (u : stage₀) : 2 ≤ (released d₀ t).card := by
  have m := u.during.leg.root_zero
  have d : d₀ s ≤ t := m.trans_le u.during.nonneg
  obtain ⟨j,e,y⟩ := u.other s
  have f : d₀ j ≤ t := le_of_not_gt (fun r => not_lt_of_ge d (u.during.frame.linked.whole _ _ y.symm r))
  have l : ({s,j} : Finset _) ⊆ released d₀ t :=
    insert_subset (in_released.mpr d) (singleton_subset_iff.mpr (in_released.mpr f))
  exact (card_pair e).symm.trans_le (card_le_card l)

end March
end NR15.Radius
