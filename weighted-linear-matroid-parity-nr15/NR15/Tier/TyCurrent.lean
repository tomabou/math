import NR15.Tier.TxTail
import NR15.Tier.TyPin
import NR15.Tier.SrLand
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
set_option maxHeartbeats 1800000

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

variable {G₁ : Matrix (Fin n) (Fin n) F}
  {κ₀ : Replace.Packet F} {π₀ p₀ : Fin n → ℤ}
  {β₀ : Spin.Structure (Fin n)}
local notation "leg" => Segment r₀ c₀ o b s
local notation "laid" => Laid τ r₀ o b s (Refill.File.rows y) c₀ κ₀ π₀ p₀ G z
local notation "base₀" => Route.basis r₀ o
local notation "marked₀" => Launch s P₀₀ d₀ k₀ u₀ G A z P₀
local notation "old₀" => Point τ r₀ (Refill.File.rows y) c₀ init o κ₀ π₀ p₀ G
local notation "billed" => 600 * (Finset.card (deposits d₀ c₀)+2)*(3*Int.toNat Δ+1)+1


theorem freeze (h : leg) (l : laid) (a : old₀) (w : marked₀) :
    Cold (block r₀ o s) s P₀₀ A z G := by
  obtain ⟨_,_,d⟩ := a.table
  refine Cold.start ?_ w.unit ?_ w.price
  · intro i e
    apply block_mem.mpr
    apply owners h a l
    rw [(Phys.printed w.ready.root.data).1]
    exact (home_iff _ _ _).mpr e
  intro i j e
  apply propext
  dsimp only
  rw [block_mem,block_mem,d.split _ _ e]

theorem Current.begin (h : leg) (l : laid) (w : marked₀)
    (f : Uncut (J₀) (Recording.label τ) (piles n z) (Wedge.home A) B.B
      (transport G (K₀)) M)
    (m : Pulls G M (base₀)) (p : Preserves G c₀ (shade n z))
    (a : Desk.Stable n y.rows z) (q : Bands.Ordered n z)
    (r : Window P₀₀ p₀ G Δ) :
    cursor G 0 := by
  unfold Laid at l
  rw [← l.run.price] at r
  refine ⟨⟨w.ready,h,w.frame,?_,⟨M,f,m⟩,reb_start r,?_,le_rfl⟩,a,q,l.bound,p⟩
  · refine ⟨?_,l.init.depth,l.shade,fun k _ => l.init.toll k⟩
    rw [(Phys.printed w.ready.root.data).1,(Phys.printed w.ready.root.data).2]
    exact ⟨_,f.chart⟩
  rw [l.limit,zero_add,Route.limit_eq]

theorem Settled.exit [Fintype H] (h : leg) (l : laid) (w : marked₀)
    (a : Settled τ y π init H₀ o b s (conclude z) G₁ J k probe B₁) :
    Clearance τ r₀ o b s c₀ z G₁ := by
  obtain ⟨U₁,H₁,hU,hH,B₂,A₁,Qout,m⟩ := a
  have f := m.cur.during
  obtain ⟨N₁,y,p⟩ := f.basis
  have q := h.formation.joined
  obtain ⟨d,r⟩ := f.frame.route.control q.separated q.initial
  have e := f.frame.above f.state
  have t : (leftTime z:ℤ) = L₀ := by unfold Laid at l;rw [l.limit,Route.limit_eq]
  rw [← t] at d e
  obtain ⟨u,n,b,_⟩ := q.outlet d w.limit e r
  refine ⟨N₁,?_,p,r,m.cur.sides,n,u,pivot_side q m.cur.sides,w.spent q (Front.walk w.ready),b⟩
  exact ⟨U₁,H₁,hU,hH,B₂,A₁,Qout,f.state,f.frame.source,y⟩

theorem Settled.bounds (v : Valid τ y π init H₀ o b)
    (a : Settled τ y π init H₀ o b s out G₁ J k probe B₁) :
    Window P₁ (evalAt n out.1.1.1.2) (exiting G₁ s u₀) Δ ∧
      Desk.Stable n y.rows out ∧ Bands.Ordered n out ∧
      ∃ lib I, Vault.Good n y.rows lib out.2 ∧ Saw I out k (K₀) J G₁ center₀ probe ∧
        B₁ = Vault.pack lib I := by
  obtain ⟨_,_,_,_,_,_,_,m⟩ := a
  obtain ⟨_,_,_,_,_,_,_,a,c⟩ := v.priors
  have g := m.cur.during.window a c v.bound v.rise
  rw [sub_self,zero_add] at g
  exact ⟨g,m.cur.stable,m.cur.neat,m.data⟩

end March
end NR15.Radius
