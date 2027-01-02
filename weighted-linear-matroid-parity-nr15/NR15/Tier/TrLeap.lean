import NR15.Tier.TrBind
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


theorem Packed.leap (u : packet A z P₀ G t J k probe B₁)
    (walk : Walk A z P₀ out)
    (a : Active w s d₀ t) (r : w.guide.point s = post)
    (l : Limit z c₀ d₀ t cap) :
    ∃ (U₁ H₁ : Type) (_ : Fintype U₁) (B₂ : Family F (Fin n) U₁)
        (A₁ : Hubs B₂ H₁) (z₁ : Cabinet F) (Qout : H₁ → FamilyOut F (Fin n))
        (w₁ : Look A₁ z₁ Qout) (G₁ : Matrix (Fin n) (Fin n) F) (e : ℕ),
      Walk w₁.peel.hubs (hopBack z₁) w₁.peel.parts out ∧
      packet A₁ z₁ Qout G₁ (t+e) J k probe (Desk.launch ((B₁,(post).val),cap)) ∧
      Active w₁ s d₀ (t+e) ∧ Wedge.home A₁ s = post ∧
      (w₁.guide.point s ≠ post ∨ cap ≤ e+elapsed z₁) := by
  obtain ⟨lib,I,g,v,rfl⟩ := u.data
  have f := u.cur.fit a
  have r₁ : w.guide.point post = post :=
    (congrArg w.guide.pin (show A.ofAxis post = A.ofAxis s from A.own _)).trans r
  obtain ⟨σ₀,y₀⟩ := f.handle r₁
  let V := Desk.plan lib I (post).val cap
  obtain ⟨σ,cards,pairs,c,setup,q⟩ :=
    u.cur.stable.encode g v u.cur.during.frame.source u.cur.panel
      (fun i => congrFun u.cur.shade_eq.symm i)
      f.ready f.head (exterior w.state u.cur.neat) y₀ l.pos (rfl : V = _)
  have m := u.cur.start a rfl q
  obtain ⟨U₁,H₁,hU,B₂,A₁,z₁,Qout,w₁,N₁,endWalk,u₁,final₁⟩ :=
    Wing.land walk l c m (Nat.zero_le _)
  have p := u₁.current
  obtain ⟨gl,vl,eq⟩ := Desk.finish_ok p.during.state p.stable v (rfl : V = _)
    setup u₁.state p.during.frame.source u₁.sides u₁.time p.bound
  rw [u₁.turn w₁] at final₁
  exact ⟨U₁,H₁,hU,B₂,A₁,z₁,Qout,w₁,_,_,endWalk,⟨p,_,_,gl,vl,eq⟩,u₁.live w₁,u₁.home,final₁⟩

end March
end NR15.Radius
