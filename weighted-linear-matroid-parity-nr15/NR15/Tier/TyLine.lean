import NR15.Tier.TyCurrent
import NR15.Tier.TyReopen
import NR15.Tier.TySync
import NR15.Tier.SrTransfer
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

variable {hdr : Header} {c : Canvas F} {probe' : ℕ → Fin n → F}
local notation "snap" => Picture τ r₀ (Refill.File.rows y) c₀ init o κ₀ π₀ p₀ G k probe c
local notation "disk" => Vault.pack lib (Canvas.start c hdr)
local notation "logbook" => Scale n (Refill.File.rows y) m (zeroInput τ (Refill.File.rows y) κ₀ π₀)
local notation "cue₀" => Blueprint r₀ o b s k probe hdr


theorem neat (l : laid) : Desk.Fresh n z := by
  unfold Laid at l
  have g : Desk.Fresh n (Uncut.thin z) := by
    rw [l.run.input]
    let t := emptyPage n y.rows (stamp τ) (padAxes π₀ 0) κ₀
    refine ⟨fun i m => tab_out 0 (fun j => (t.line j).1) m,
      fun i m => tab_out 0 (fun j => (t.line j).2.1) m,?_⟩
    intro i m
    exact dif_neg (not_lt.mpr m)
  exact ⟨g.pin,g.price,g.term⟩

theorem loaded (l : laid) (a : Desk.EmptyOutside n z) (e : snap) (h : leg) (p : cue₀)
    (u : Sync n y.rows lib c) :
    Desk.Stable n y.rows z ∧ Vault.Good n y.rows lib z.2 := by
  obtain ⟨j,m⟩ := u.read (see h l e p).current.thin_eq
  refine ⟨⟨l.row,a,neat l,l.init.depth,?_,m⟩,j⟩
  change ∀ i : Fin n, Pile.Sums i.val (piles n (Uncut.thin z) i)
  unfold Laid at l
  rw [l.run.input]
  exact fun i => Refill.sums_towers (emptyPage n y.rows (stamp τ) (padAxes π₀ 0) κ₀) i.isLt

theorem sweep (v : Valid τ y π init H₀ o b) (h : leg)
    (g : HintOk R s d₀ L₀) (e : snap) (p : cue₀)
    (u : Sync n y.rows lib c) (x : logbook)
    (r : Window P₀₀ p₀ G Δ) :
    ∃ z L I' lib' ticks,
      Laid τ r₀ o b s y.rows c₀ κ₀ π₀ p₀ G z ∧
      Clearance τ r₀ o b s c₀ z L ∧
      Saw I' (conclude z) k (K₀) (Route.contact r₀ o) L center₀ probe ∧
      Trace (disk,R) (Vault.pack lib' I',R) ticks ∧ ticks ≤ billed ∧
      Window P₁ (evalAt n (conclude z).1.1.1.2) (exiting L s u₀) Δ ∧
      Sync n y.rows lib' (resume I') := by
  obtain ⟨z,b₀,blank⟩ := precise h e.math
  obtain ⟨stable,z₀⟩ := loaded b₀ blank e h p u
  have y₀ := see h b₀ e p
  have f := (transfer_input x b₀.run.input).bands
  obtain ⟨U,H,fU,fH,B,A,P₀,M,boot,uc,md,pa⟩ := b₀.ready
  have w := Current.begin h b₀ boot uc md pa stable f r
  have a : packet A z P₀ G 0 (Route.contact r₀ o) k probe disk :=
    ⟨w,lib,c.start hdr,z₀,y₀,rfl⟩
  obtain ⟨L,B₂,t,y₁,b₂,r₁⟩ :=
    a.execute v g (Front.walk boot.ready) (freeze h b₀ e.math boot)
  have exit₁ := r₁.exit h b₀ boot
  obtain ⟨W,s₁,_,lib₁,I₁,j₁,v₁,eq⟩ := r₁.bounds v
  rw [eq] at y₁
  exact ⟨z,L,I₁,lib₁,t,b₀,exit₁,v₁,y₁,b₂,W,
    Sync.resume j₁ s₁.tight (scaled b₀ x).width s₁.rows v₁.current.thin_eq v₁.copied⟩

end March
end NR15.Radius
