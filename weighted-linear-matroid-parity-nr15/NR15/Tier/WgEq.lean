import NR15.Tier.WgChild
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

local notation "q₀" => Route.owner r₀ m
local notation "P₀" => Route.price r₀ m

theorem exact_shared (h : Prior τ y r π J H₀ m β T A₀)
    (c : Old.Scene τ y r α p init J C W cuts H₀) (u : m ≤ y.count)
    (e : ChildrenAt τ q₀ y.rows κ γ ((r₀).contact m) G M
      ((r₀).basis m) π' p' P₀ color)
    (w : Exact q₀ π init P₀ p' G) (x : Quiet q₀ π init i)
    (z : Recording.label τ i ≠ Recording.label τ j) :
    shared y.tape i j 0 m = shared κ i j 0 κ.1 := by
  obtain ⟨J',f⟩ := e.book
  obtain ⟨T',B₀,F₀,t,v,a,_,_,g⟩ := f.saved
  let L := {j | q₀ j = q₀ i}
  have r₁ : Closed L β := fun s t r p => ((h.same s t).mpr r).symm.trans p
  have r₂ : Closed L γ := fun s t r p => (e.sub _ _ r).symm.trans p
  have z₁ : forestForm Contacts.emptyForm A₀ = forestForm F₀ B₀ :=
    Contacts.physical_unique ((old_chart h c u e).trans (g.trans f.chart).symm)
  have z₂ : Pulls G (mat B₀) (mat A₀) := by rw [v,← h.basis];exact e.link
  have l₁ : Here L P₀ p' G 0 := by
    intro s t k
    refine ⟨by simp only [L,Set.mem_ofPred_eq,e.split _ _ k],?_⟩
    intro _
    simpa only [add_zero] using e.price s t k
  have l₂ : Here L p' P₀ G⁻¹ 0 := by
    intro s t k
    have m := internal_inverse e.split _ _ k
    refine ⟨by simp only [L,Set.mem_ofPred_eq,m],?_⟩
    intro y
    rw [add_zero]
    exact w _ _ (fun j g => x _ (g.trans (m.trans y))) k
  have d : Wedge.Legal P₀ (tones n y.rows) (Contacts.emptyForm (F:=F)) :=
    fun _ _ k => False.elim (k rfl)
  have k := local_pair_eq (Phys.Reader.binary τ) (κ:=y.tape) h.tape.taped t.taped h.pairs f.pairs
    h.full f.full d a z₁ e.unit z₂ r₁ r₂ l₁ l₂ rfl z
  rw [h.nodes,← f.size] at k
  exact k

end NR15.Radius
