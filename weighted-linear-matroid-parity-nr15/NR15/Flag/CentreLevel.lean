import NR15.Tier.TrCourse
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


variable {t : ℤ} {w : Look A z P₀}

private theorem source_exists {E : A.Resolution} (g : Guide E) (i : Fin n)
    (hi : g.stage.level i = 2) : ∃ j, B.c j ≠ 0 := by
  by_contra! h
  have e0 : B.c = 0 := funext h
  have all (j : Fin n) : A.Blocks univ B.c (axis F j) := by
    intro T _ v
    rw [e0] at v
    have m := v (cons 0 (cons 1 0)) (kernel_eq.mpr (by
      change 0 * (1 : F) + _ = _ ∧ ((0 : Fin n → F) ∘ _) ⬝ᵥ _ = _ ∧
        _ = (1 : F) • ((0 : Fin n → F) ∘ _) + _
      simp [Function.comp_def]
      rfl))
    exact one_ne_zero (cons_eq_zero.mp (cons_eq_zero.mp m).2).1
  have f := (g.hot i).mp hi
  have eq (j : Fin n) (u : A.ofAxis j = A.ofAxis i) : j = g.pin (A.ofAxis i) := by
    by_contra ne
    have act : g.active j := by simp [Guide.active,Guide.point,u,f,ne]
    have zero := g.member act _ (all j)
    rw [axis_dot] at zero
    simp [Guide.vec,Guide.point,u,axis,ne] at zero
  obtain ⟨a,ha⟩ := A.exists_tip (A.ofAxis i)
  exact A.diff a (by rw [ha]; exact (eq _ ha).trans (eq _ (A.own _)).symm)

private theorem pin_misses {E : A.Resolution} (g : Guide E) (i : Fin n)
    (hi : g.stage.level i = 2) (zero : B.c (g.stage.pin i) = 0) :
    ∃ j, B.c j ≠ 0 ∧ g.stage.pin j ≠ g.stage.pin i := by
  obtain ⟨j,hj⟩ := source_exists g i hi
  refine ⟨j,hj,fun same => ?_⟩
  have hot := (g.hot j).mp (by rw [← g.stage.common j,same,g.stage.common i,hi])
  have e : g.point j = g.stage.pin i := by
    rw [← same]
    simp [Guide.stage,Guide.who,hot]
  have n : j ≠ g.point j := fun a => hj (by rw [a,e,zero])
  have act : g.active j := by simp [Guide.active,hot,n]
  have h := E.source _ (g.member act)
  rw [Guide.vec,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,e,zero,smul_zero,sub_zero] at h
  exact hj h

namespace March

theorem misses (h : During τ y π init H₀ o b s A z P₀ G t) (p : Preserves G (rowBits n y.rows) (shade n z)) (w : Look A z P₀)
    (i : Fin n) (hi : w.guide.stage.level i = 2) (bs : (rowBits n y.rows) s = true)
    (bl : (rowBits n y.rows) (w.guide.stage.pin i) = false) :
    ∃ j : Fin n, d₀ j ≤ t ∧ rowBits n y.rows j = true ∧
      w.guide.stage.pin j ≠ w.guide.stage.pin i := by
  have v := h.leg.formation.joined
  have mono : MonoRow (rowBits n y.rows) true (center s u₀) :=
    fun _ hj => (v.column hj).1.trans bs
  have m := p.mono mono
  have sh : shade n z = rowBits n y.rows := by
    funext j
    have e := congrFun h.past.paint j
    change (if shade n z j then (1:ℤ) else -1) = (if rowBits n y.rows j then 1 else -1) at e
    cases r : shade n z j <;> cases q : rowBits n y.rows j <;> simp [r,q] at e ⊢
  rw [sh,← h.frame.source] at m
  have lit (j : Fin n) (hj : eqRow B z.1.1 j ≠ 0) :
      d₀ j ≤ t ∧ rowBits n y.rows j = true := by
    have l := (actual_tight B z.1.1 h.frame.price).source j hj
    refine ⟨?_, m j l.1⟩
    by_contra! ht
    exact (h.frame.isolated v.separated v.initial).1 j ht l.1 |>.ne l.2.symm
  have zero : eqRow B z.1.1 (w.guide.stage.pin i) = 0 := by
    by_contra nz
    exact Bool.false_ne_true (bl.symm.trans (lit _ nz).2)
  obtain ⟨j,nj,miss⟩ := pin_misses w.guide i hi zero
  exact ⟨j,(lit j nj).1,(lit j nj).2,miss⟩

theorem Current.misses (h : Current τ y π init H₀ o b s A z P₀ G t) (w : Look A z P₀)
    (i : Fin n) (hi : w.guide.stage.level i = 2) (bs : (rowBits n y.rows) s = true)
    (bl : (rowBits n y.rows) (w.guide.stage.pin i) = false) :
    ∃ j : Fin n, d₀ j ≤ t ∧ rowBits n y.rows j = true ∧
      w.guide.stage.pin j ≠ w.guide.stage.pin i :=
  March.misses h.during h.sides w i hi bs bl

end March
end NR15.Radius

