import NR15.Tier.TvFast
import NR15.Tier.TwDial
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


theorem Dial.limit (r : Dial x₁ s d t A z) (w : Look A z P₀) :
    Limit z (shade n z) d t (prompt x₁) := by
  have a (m : ℕ) : m ≤ prompt x₁ ↔ m ≤ leftTime z ∧
      ∀ i, shade n z i = true → t < d i → t+m ≤ d i := by
    rw [prompt,least_iff,r.width,r.rem]
    refine ⟨fun ⟨q,p⟩ => ⟨q,?_⟩,fun ⟨q,p⟩ => ⟨q,?_⟩⟩
    · intro i b e
      have h := p i.val i.isLt
      rw [waitAt,r.time,r.dates,ite_eq_left (And.intro ((r.rows i).mpr b) (not_le.mpr e))] at h
      omega
    intro i b
    let j : Fin n := ⟨i,b⟩
    change m ≤ waitAt x₁ j.val
    simp only [waitAt,r.rows,r.time,r.dates,r.rem]
    split
    next l => have := p j l.1 (lt_of_not_ge l.2);omega
    exact q
  have m := (a (prompt x₁)).mp le_rfl
  refine ⟨(a 1).mpr ⟨w.positive,by intros;omega⟩,m.1,m.2,?_⟩
  apply or_iff_not_imp_left.mpr
  intro e
  by_contra y
  apply Nat.not_succ_le_self (prompt x₁)
  refine (a _).mpr ⟨lt_of_le_of_ne m.1 e,?_⟩
  intro i l b
  have g := m.2 i l b
  have u : d i ≠ t+prompt x₁ := fun f => y ⟨i,l,f⟩
  omega

structure HintOk (R : Hint) (s : Fin n) (d : Fin n → ℤ) (l : ℤ) : Prop where
  index : R.1 = s.val
  len : R.2.1 = l
  list : ∀ i : Fin n, R.2.2 i.val = d i

theorem Packed.head (u : data₀ B₁) :
    B₁.1.1.1 = (Uncut.thin z).1.1 ∧ B₁.2.2.1 = k := by
  obtain ⟨_,_,_,v,rfl⟩ := u.data
  exact ⟨congrArg (fun t : Cabinet F => t.1.1) v.current.thin_eq,v.current.count⟩

theorem Packed.dial (u : data₀ B₁) (e : HintOk R s d₀ L₀) :
    Dial (B₁,R) s d₀ t A z := by
  have y₁ := u.cur.during.state.root.data
  have m : rem (B₁,R) = leftTime z := (congrArg (fun y : Drive F => y.2.2.1) u.head.1).trans rfl
  have h : (B₁,R).1.1.1.1.1.1 = (Uncut.thin z).1.1.1.1 := congrArg (fun y : Drive F => y.1.1) u.head.1
  refine ⟨(congrArg (fun y : Data F => y.1.1) h).trans y₁.length,?_,m,?_,e.list,
    ?_,e.index,u.cmd,h⟩
  · intro i
    change i.val < (B₁,R).1.1.1.1.1.1.1.2 ↔ Hubs.side (Front.small n z.1.1.1.1.1.2) i = true
    rw [h];simp [Hubs.side,Uncut.thin,Uncut.thinPacket,Uncut.thinData]
  · change R.2.1 - rem (B₁,R) = t
    rw [e.len,m,← u.cur.during.time];omega
  intro i
  change (B₁,R).1.1.1.1.1.1.2.1 _ = _
  rw [h];exact y₁.hub i

end March
end NR15.Radius
