import NR15.Tier.SwPrior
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

theorem Prior.same_change (h : Prior τ y r π J H₀ m β T A₀) :
    physical (form A₀) = onChildren ((r₀).owner m) J := by
  ext i j
  by_cases e : (r₀).owner m i = (r₀).owner m j
  · exact (h.fit i j ((h.same _ _).mp e)).trans (onChildren_same e).symm
  rw [onChildren_diff e]
  exact not_ne_iff.mp (fun z => e ((h.same _ _).mpr (form_local h.tape.clean.built i j z)))

theorem Prior.bound (h : Prior τ y r π J H₀ (o+b) β T A₀)
    (g : Segment r₀ color o b s) (x : i ∈ (r₀).zone o) (w : j ∈ (r₀).zone o)
    (u : i ∈ Y₀) (v : j ∉ Y₀) : 2 * (r₀).now o b ≤ radius Y₀ β := by
  have z := shared_lower h.tape.taped u v
  rw [h.nodes,shared_join] at z
  have d : shared y.tape i j (0+o) b = (r₀).now o b := by
    rw [Nat.zero_add,shared,Route.now,elapsedAt]
    apply sum_congr rfl
    intro l a
    have e := g.nested (Nat.zero_le l) (mem_range.mp a)
    rw [Nat.add_zero] at e
    exact ite_eq_left ⟨e x,e w⟩
  rw [d] at z
  have r : 0 ≤ shared y.tape i j 0 o := by
    apply sum_nonneg
    intro k _
    rw [amountAt];split <;> simp
  omega

theorem Prior.marked (h : Prior τ y r π J H₀ (o+b) β T A₀)
    (a : Old.Source τ y r α π p init J C W)
    (c : Old.Scene τ y r α p init J C W cuts H₀)
    (g : Segment r₀ color o b s) (d : o+b ≤ y.count) :
    physical (form A₀) = Uncut.change k₀ ((r₀).basis o) := by
  obtain ⟨β',T',B,h'⟩ := take_prior a ((Nat.le_add_right o b).trans d) H₀
  have k : LocalMap ((r₀).owner (o+b)) ((r₀).basis o) := by
    rw [h'.basis]
    apply local_built h'.tape.clean.built
    intro i j z
    exact (g.class_iff le_rfl).mpr (.inl ((h'.same i j).mpr z))
  have t : Uncut.change ((r₀).contact o) ((r₀).basis o) = J := by
    obtain ⟨M,_,u,f⟩ := accumulated (fun i hi => c.flow.rows i (by omega : i < y.count)) (k:=o) rfl
    rw [u,transport_change,f]
    exact c.raw
  rw [h.same_change,change_local k,t]

end NR15.Radius
