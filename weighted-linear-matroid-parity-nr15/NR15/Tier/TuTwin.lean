import NR15.Tier.TuPair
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


theorem Current.twin (u : stage₀) (l : (released d₀ t).card ≤ 2)
    (i : Fin n) (e : i ∈ released d₀ t) :
    ∃ j, duo {a | A.ofAxis a = A.ofAxis i} (Wedge.home A i) j := by
  let h := Wedge.home A i
  have y : A.ofAxis h = A.ofAxis i := A.own _
  obtain ⟨j,z,g⟩ := u.other h
  have y' := g.symm.trans y
  have inside (k) (m : A.ofAxis k = A.ofAxis i) : k ∈ released d₀ t :=
    in_released.mpr (le_of_not_gt (fun r => not_lt_of_ge (in_released.mp e)
      (u.during.frame.linked.whole _ _ m r)))
  refine ⟨j,y,y',z,?_⟩
  have q : ({h,j} : Finset _) = released d₀ t :=
    eq_of_subset_of_card_le (insert_subset (inside _ y) (singleton_subset_iff.mpr (inside _ y')))
      (l.trans_eq (card_pair z).symm)
  intro k r
  have a := inside _ r
  rw [← q,mem_insert,mem_singleton] at a
  exact a

theorem Current.small (u : stage₀) (w : Look A z P₀) (l : (released d₀ t).card ≤ 2) :
    points w (released d₀ t) ≤ 118 := by
  apply (u.still w).le l
  intro i e
  obtain ⟨j,g⟩ := u.twin l i e
  have p := (TwinTree.tight u.during.state.root.data).mp u.stable.tight (A.ofAxis i)
  cases p with
  | flat a => exact (a i rfl).trans_le (by decide)
  | tall _ _ v _ => exact le_of_eq ((v j g).one i rfl)

theorem Current.no_active (u : stage₀) (l : (released d₀ t).card ≤ 2) (w : Look A z P₀) :
    ¬Active w s d₀ t := by
  have d : d₀ s ≤ t := u.during.leg.root_zero.trans_le u.during.nonneg
  obtain ⟨j,_,_,_,v⟩ := u.twin l s (in_released.mpr d)
  intro a
  obtain ⟨i,k,m,n,r,u,z⟩ := a.big.two
  exact z (((v _ m).resolve_left r).trans ((v _ n).resolve_left u).symm)

end March
end NR15.Radius
