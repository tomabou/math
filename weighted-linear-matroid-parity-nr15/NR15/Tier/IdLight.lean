import NR15.Tier.TrCourse
import NR15.Tier.IcLight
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
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express.Light
variable {gate : Set (Fin n) → Bool → Prop}


def before (d : Fin n → ℤ) (t : ℤ) : Set (Fin n) := {i | d i ≤ t}

theorem twins (τ : Reprice.Task X n) (i : Fin n) :
    ∃ j, i ≠ j ∧ Recording.label τ i = Recording.label τ j := by
  rcases τ.ends i with e|e
  · exact ⟨τ.snd (τ.name i),fun h => τ.diff _ (e.trans h),by simp [Recording.label]⟩
  exact ⟨τ.fst (τ.name i),fun h => (τ.diff _).symm (e.trans h),by simp [Recording.label]⟩

theorem family (h : During τ y π init H₀ o b s A z P₀ G t)
    (e : Recording.label τ i = Recording.label τ j) : w.guide.stage.pin i = w.guide.stage.pin j := by
  obtain ⟨M,u,_⟩ := h.basis
  obtain ⟨β,v,q⟩ := verify h.state (Phys.Reader.binary τ) u h.past.depth
  obtain ⟨_,_,_,f,_⟩ := v.saved
  have p := (q i j).mp (closed_pair (Phys.Reader.binary τ) f.clean.built v.pairs
    (by rw [v.full];exact Set.mem_univ _) e)
  exact w.guide.together p

theorem prior (h : o+b ≤ y.count)
    (a : Segment r₀ (rowBits n y.rows) o b s)
    (c : Old.Scene τ y r α p init J C W cuts H₀)
    (e : Recording.label τ i = Recording.label τ j) : d₀ i = d₀ j := by
  apply a.same_time
  have q : o ≤ y.count := by omega
  clear h a
  induction o with
  | zero => exact e
  | succ o ih => exact ((c.flow.rows o q).join _ _).mpr (.inl (ih (by omega)))

theorem entered (h : During τ y π init H₀ o b s A z P₀ G t)
    (w : Look A z P₀) (v : w.guide.stage.level i = 2) :
    w.groupOf i ⊆ before (d₀) t := by
  intro j u
  change d₀ j ≤ t
  apply le_of_not_gt
  intro x
  have q := h.frame
  have m := h.leg.formation.joined
  have a : w.res.dark (A.ofAxis j) := (actual_tight B z.1.1 q.price).dark q.linked.whole
    (q.contacts.isolated (q.isolated m.separated m.initial)) w.guide x
  have l := (w.guide.cold j).mpr a
  rw [w.group_level u,v] at l
  contradiction

theorem full_group (h : During τ y π init H₀ o b s A z P₀ G t)
    (a : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W cuts H₀) (m : o+b ≤ y.count)
    (w : Look A z P₀) (v : w.guide.stage.level i = 2)
    (u : Balanced (rowBits n y.rows) gate)
    (miss : rowBits n y.rows s = true → rowBits n y.rows (w.guide.stage.pin i) = false →
      ∃ j, d₀ j ≤ t ∧ rowBits n y.rows j = true ∧ w.guide.stage.pin j ≠ w.guide.stage.pin i)
    (r₁ : gate (w.groupOf i) (rowBits n y.rows (w.guide.stage.pin i))) :
    gate (before (d₀) t) (rowBits n y.rows s) := by
  refine u _ _ (entered h w v) ?_ r₁
  intro q r
  obtain ⟨j,p,f,e⟩ := miss q r
  obtain ⟨k,z₁,l⟩ := twins τ j
  have y₁ := prior m h.leg c l
  have b : rowBits n y.rows k = true := by
    have g := a.same _ _ l
    cases x : rowBits n y.rows k <;> simp [tones,Branched.signs,f,x] at g ⊢
  refine ⟨j,k,z₁,p,y₁.symm.trans_le p,fun t => e (congrArg Subtype.val t),?_,f,b⟩
  exact fun t => e ((family (w:=w) h l).trans (congrArg Subtype.val t))

end March
end NR15.Radius
