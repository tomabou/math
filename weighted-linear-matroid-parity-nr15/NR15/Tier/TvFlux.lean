import NR15.Tier.TuTwin
import NR15.Tier.TvRank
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

local notation "hole" => released d₀ t


def ripe (d : Fin n → ℤ) (t : ℤ) := 2 < (released d t).card

theorem has_triple (d : Fin n → ℤ) (L : ℤ) : ∃ k : ℕ, ripe d k ∨ L ≤ k :=
  ⟨L.toNat,.inr (by omega)⟩

def date (d : Fin n → ℤ) (L : ℤ) : ℤ := Nat.find (has_triple d L)

def tickets (d : Fin n → ℤ) (c : Fin n → Bool) (L δ : ℤ) :=
  bills (deposits d c) (date d L) L δ

variable {δ : ℤ}
theorem dated (a : 0 ≤ t) (u : t < l) (b : 0 ≤ δ) (e : ripe d t)
    (q : t ∉ tickets d color l δ) : ripe d (t-δ-1) := by
  have ht : date d l ≤ t := by
    have h : ripe d t.toNat := by rw [Int.toNat_of_nonneg a];exact e
    have := Nat.find_min' (has_triple d l) (Or.inl h)
    unfold date;omega
  have y : date d l ≤ t-δ-1 := by
    by_contra! u
    exact q (has_bill _ (.inr (.inl rfl)) ht (by omega))
  have z : ripe d (date d l) ∨ l ≤ date d l := Nat.find_spec (has_triple d l)
  exact lt_of_lt_of_le (z.resolve_right (by omega)) (card_le_card (released_mono d y))

structure Valid (τ : Reprice.Task X n) (y : Refill.File F) (π init : Fin n → ℤ)
    (H₀ : Form F (Fin n → F)) (o b : ℕ) : Prop where
  priors : ∃ r α p J C W cuts,
    Old.Source τ y r α π p init J C W ∧ Old.Scene τ y r α p init J C W cuts H₀
  bound : o+b ≤ y.count
  rise : ∀ i, init i ≤ π i + 8

def Hold (w : Look A z P₀) (S : Finset (Fin n)) (s : Fin n) (P : Fin n → ℤ)
    (G : Matrix (Fin n) (Fin n) F) :=
  w.guide.stage.level s ≠ 2 → Cold S s P A z G

local notation "reservations" => tickets d₀ c₀ L₀ Δ

theorem Current.active (v : Valid τ y π init H₀ o b)
    (u : stage₀) (e : ripe d₀ t) (q : t ∉ reservations)
    (c : Hold w (block r₀ o s) s P₀₀ G) : Active w s d₀ t := by
  have d := u.during
  have f := d.time
  have p := w.positive
  have t₁ := d.nonneg
  have δ₀ := slack_nonneg y.rows π init
  have y₁ := dated t₁ (show t < L₀ by omega) δ₀ e q
  obtain ⟨r,α,p₀,J,C,W,cuts,a,g⟩ := v.priors
  have j (i) (l : i ∈ released d₀ (t-Δ-1)) : A.ofAxis s = A.ofAxis i :=
    d.joined a g v.bound v.rise (by have := in_released.mp l;omega)
  constructor
  · obtain ⟨i,k,m,hi,hk,hm,x,y,z⟩ := two_lt_card_iff.mp y₁
    exact broad_three i k m (j _ hi).symm (j _ hk).symm (j _ hm).symm x z y.symm
  · by_contra h
    have z := c h
    have sub : released d₀ (t-Δ-1) ⊆ block r₀ o s := fun i l => z.sub i (j i l)
    have b' := d.growth a g v.bound v.rise z (lt_of_lt_of_le y₁ (card_le_card sub))
    exact q (has_bill _ (.inl rfl) t₁ (by omega))
  intro i h l
  rw [u.shade_eq] at h
  by_cases m : d₀ i + Δ < t
  · exact (d.joined a g v.bound v.rise m).symm
  exact (q (has_bill _ (.inr (.inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)))
    l (by omega))).elim

end March
end NR15.Radius
