import NR15.Tier.SwSuffix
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

variable {h : During τ y π init H₀ o b s A z P₀ G t}

theorem gathered (a : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W cuts H₀)
    (g : Segment r₀ (rowBits n y.rows) o b s) (m : o+b ≤ y.count)
    (w : Footprint false κ γ (Recording.label τ) π' p' σ' J₀ D M)
    (q : Fin n → Y) (eq : ∀ i j, γ.together i j → q i = q j)
    (k : Pulls G M ((r₀).basis o))
    (u : Window ((r₀).price (o+b)) p' (exiting G s u₀) l)
    (z : 0 ≤ l) (e : l < L₀ - d₀ j) : q s = q j := by
  by_contra r
  let Y₀ := {k | q s = q k}
  have pairs (i j) (h : Recording.label τ i = Recording.label τ j) : q i = q j := by
    obtain ⟨_,_,_,y₁,_⟩ := w.saved
    exact eq i j (closed_pair (Phys.Reader.binary τ) y₁.clean.built w.pairs
      (by rw [w.full];exact Set.mem_univ _) h)
  obtain ⟨β,T,A₀,h⟩ := take_prior a m H₀
  have p₁ : Paired Y₀ β :=
    old_paired h.pairs (fun i j t => by simp [Y₀,pairs i j t])
  have f := extra_legal g.formation.joined ((r₀).now o b)
  rw [← g.price] at f
  have k₁ : Pulls (exiting G s u₀) M (mat A₀) := by
    rw [← h.basis,g.basis]
    exact k.comp (D:=changeAt s (summed u₀)) (fun _ => rfl)
  have t := book_distance h.tape.clean.built p₁ h.full f w
    (fun i j y m => (show _ = _ from m).trans (eq i j y)) (h.correction a c g m) u k₁ z
  have t' := h.suffix (Y₀:=Y₀) g rfl r
  omega


theorem During.window (h : During τ y π init H₀ o b s A z P₀ G t)
    (a : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W cuts H₀)
    (m : o+b ≤ y.count) (x : ∀ i, init i ≤ π i + 8) :
    Window P₁ q₀ D₀ (L₀ - t + Δ) := by
  obtain ⟨M,u,v⟩ := h.basis
  obtain ⟨_,b,_⟩ := verify h.state (Phys.Reader.binary τ) u h.past.depth
  exact compare_window a c h.leg m b x v (fun k => h.past.fee k (mem_univ k))
    h.nonneg (by have := h.time;omega) h.frame.route (h.frame.above h.state) h.backward

theorem During.joined (h : During τ y π init H₀ o b s A z P₀ G t)
    (a : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W cuts H₀)
    (m : o+b ≤ y.count) (x : ∀ i, init i ≤ π i + 8) (e : d₀ j + Δ < t) :
    A.ofAxis s = A.ofAxis j := by
  obtain ⟨M,u,v⟩ := h.basis
  obtain ⟨_,b,y₀⟩ := verify h.state (Phys.Reader.binary τ) u h.past.depth
  have := h.time
  have := slack_nonneg y.rows π init
  exact gathered a c h.leg m b A.ofAxis (fun i j k => (y₀ i j).mp k) v
    (h.window a c m x) (by omega) (by omega)

end NR15.Radius
