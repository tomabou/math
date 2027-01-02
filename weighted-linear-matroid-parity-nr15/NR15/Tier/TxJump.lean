import NR15.Tier.TxPrice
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


def Retreat (τ : Reprice.Task X n) (y : Refill.File F) (π init : Fin n → ℤ)
    (H₀ : Form F (Fin n → F)) (o b : ℕ) (s : Fin n)
    (A : Hubs B H) (z : Cabinet F) (P₀ : H → FamilyOut F (Fin n))
    (G : Matrix (Fin n) (Fin n) F) (t : ℤ) (m : ℕ) :=
  ∀ w : Look A z P₀,
    Hold w (block (Old.replay τ y H₀) o s) s (Route.price (Old.replay τ y H₀) o) G ∧
    cost w s (Route.delay (Old.replay τ y H₀) o b) t
      (tickets (Route.delay (Old.replay τ y H₀) o b) (rowBits n y.rows)
        (Route.now (Old.replay τ y H₀) o b) (slack y.rows π init)) < m

local notation "retreat" => Retreat τ y π init H₀ o b s

theorem Packed.quick (u : data₀ B₁) (e : HintOk R s d₀ L₀)
    (a : Active w s d₀ t) (j : Walk w.peel.hubs (hopBack z) w.peel.parts out) :
    ∃ (U₁ H₁ : Type) (_ : Fintype U₁) (B₂ : Family F (Fin n) U₁)
        (A₁ : Hubs B₂ H₁) (z₁ : Cabinet F) (Qout : H₁ → FamilyOut F (Fin n))
        (w₁ : Look A₁ z₁ Qout) (G₁ : Matrix (Fin n) (Fin n) F) (e₁ : ℕ),
      Walk w₁.peel.hubs (hopBack z₁) w₁.peel.parts out ∧
      packet A₁ z₁ Qout G₁ (t+e₁) J k probe wait ∧
      Active w₁ s d₀ (t+e₁) ∧ Wedge.home A₁ s = post ∧
      (w₁.guide.point s ≠ post ∨ lim ≤ e₁+elapsed z₁) := by
  have g := u.dial e
  have l := g.limit w
  rw [u.cur.shade_eq] at l
  unfold pre
  by_cases r : w.guide.point s = post
  · rw [ite_eq_left ((g.run w).mpr ⟨a,r⟩),call,g.leader]
    exact u.leap (.step w j) a r l
  rw [ite_eq_right (fun p => r ((g.run w).mp p).2)]
  refine ⟨U,H,inferInstance,B,A,z,P₀,w,G,0,j,?_,?_,rfl,.inl r⟩
  · rw [Nat.cast_zero,add_zero];exact u
  rw [Nat.cast_zero,add_zero];exact a

theorem Packed.jump (v : Valid τ y π init H₀ o b) (u : data₀ B₁)
    (e : HintOk R s d₀ L₀) (c : reserve)
    (j : Walk w.peel.hubs (hopBack z) w.peel.parts out) :
    Admissible (B₁,R) ∧
    ∃ (U₁ H₁ : Type) (_ : Fintype U₁) (B₂ : Family F (Fin n) U₁)
        (A₁ : Hubs B₂ H₁) (z₁ : Cabinet F) (Qout : H₁ → FamilyOut F (Fin n))
        (G₁ : Matrix (Fin n) (Fin n) F) (t₁ : ℤ),
      Walk A₁ z₁ Qout out ∧ packet A₁ z₁ Qout G₁ t₁ J k probe after ∧
      retreat A₁ z₁ Qout G₁ t₁ step₀ := by
  have g := u.dial e
  by_cases a : Active w s d₀ t
  · obtain ⟨U₁,H₁,hU,B₂,A₁,z₁,Qout,w₁,G₁,e₁,j₁,m,d,h,f⟩ := u.quick e a j
    refine ⟨u.admissible m w₁,_,_,inferInstance,_,_,_,_,_,_,j₁,m.step w₁,?_⟩
    have l := g.limit w
    rw [u.cur.shade_eq] at l
    intro w₂
    exact ⟨fun r => (r (w₁.grows w₂ s d.hot)).elim,u.cur.fast a l m.cur d h f w₂⟩
  have y₀ : wait = B₁ := ite_eq_right (fun r => a ((g.run w).mp r).1)
  have q : packet A z P₀ G (t+(0:ℕ)) J k probe wait := by
    rw [Nat.cast_zero,add_zero,y₀];exact u
  refine ⟨u.admissible q w,_,_,inferInstance,_,_,_,_,_,_,j,q.step w,?_⟩
  rw [Nat.cast_zero,add_zero]
  exact fun w₂ => ⟨follow c w₂,u.cur.slow v c a w₂⟩

end March
end NR15.Radius
