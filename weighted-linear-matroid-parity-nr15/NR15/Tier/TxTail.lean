import NR15.Tier.TxJump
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

local notation "reservations" => tickets d₀ c₀ L₀ Δ
local notation "reserve" => Hold w (block r₀ o s) s P₀₀ G

variable {R : Hint} {x₁ : Seat F}
local notation "data₀" => Packed τ y π init H₀ o b s A z P₀ G t J k probe

local notation "step₀" => cost w s d₀ t reservations
local notation "lim" => prompt (B₁,R)
local notation "wait" => pre (B₁,R)
local notation "after" => hop (B₁,R)


local notation "retreat" => Retreat τ y π init H₀ o b s

def Settled (τ : Reprice.Task X n) (y : Refill.File F) (π init : Fin n → ℤ)
    (H₀ : Form F (Fin n → F)) (o b : ℕ) (s : Fin n)
    (z : Cabinet F) (G : Matrix (Fin n) (Fin n) F)
    (J : Matrix (Fin n) (Fin n) F) (k : ℕ) (probe : ℕ → Fin n → F) (B₁ : Vault.Box F) :=
  ∃ (U₁ H₁ : Type) (_ : Fintype U₁) (_ : Fintype H₁)
      (B₂ : Family F (Fin n) U₁) (A₁ : Hubs B₂ H₁)
      (Qout : H₁ → FamilyOut F (Fin n)),
    Packed τ y π init H₀ o b s A₁ z Qout G
      (Route.now (Old.replay τ y H₀) o b) J k probe B₁

theorem Packed.finish (v : Valid τ y π init H₀ o b) (u : data₀ B₁)
    (e : HintOk R s d₀ L₀) (walk : Walk A z P₀ out)
    (f : retreat A z P₀ G t m) :
    ∃ G₁ B₂ l, Trace (B₁,R) (B₂,R) l ∧ l ≤ m ∧
      Settled τ y π init H₀ o b s out G₁ J k probe B₂ := by
  induction m generalizing U H B A z P₀ G t B₁ with
  | zero =>
    cases walk with
    | stop a r =>
      have y := u.cur.during.time
      rw [r,Nat.cast_zero,add_zero] at y
      exact ⟨G,B₁,0,.stop _ ((u.left R).trans r),le_rfl,
        U,H,inferInstance,inferInstance,B,A,P₀,y ▸ u⟩
    | step w => exact (Nat.not_lt_zero _ (f w).2).elim
  | succ m ih =>
    cases walk with
    | stop a r =>
      have y := u.cur.during.time
      rw [r,Nat.cast_zero,add_zero] at y
      exact ⟨G,B₁,0,.stop _ ((u.left R).trans r),Nat.zero_le _,
        U,H,inferInstance,inferInstance,B,A,P₀,y ▸ u⟩
    | step w tail =>
      obtain ⟨c,g⟩ := f w
      obtain ⟨ready,_,_,_,_,_,_,_,_,_,j,p,r⟩ := u.jump v e c tail
      obtain ⟨G₁,B₂,l,h,l₁,g₁⟩ := ih p j
        (fun w' => ⟨(r w').1,(r w').2.trans_le (Nat.le_of_lt_succ g)⟩)
      exact ⟨G₁,B₂,l+1,.go _ _ _ ready h,Nat.succ_le_succ l₁,g₁⟩

theorem Packed.execute (v : Valid τ y π init H₀ o b) (u : data₀ B₁)
    (e : HintOk R s d₀ L₀) (walk : Walk A z P₀ out)
    (f : Cold (block r₀ o s) s P₀₀ A z G) :
    ∃ G₁ B₂ l, Trace (B₁,R) (B₂,R) l ∧
      l ≤ 600 * ((deposits d₀ c₀).card+2)*(3*(Δ).toNat+1)+1 ∧
      Settled τ y π init H₀ o b s out G₁ J k probe B₂ :=
  u.finish v e walk (fun w => ⟨fun _ => f,Nat.lt_succ_of_le (u.cur.initial w)⟩)

end March
end NR15.Radius
