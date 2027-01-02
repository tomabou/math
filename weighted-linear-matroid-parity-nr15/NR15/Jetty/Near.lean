import NR15.Pine.Ride
import NR15.Root.HiSheltered
import NR15.Root.HiBottom
import NR15.Meter.Rule
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pine




open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}


open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}
variable {a a' : Fin n → Fin n} {h h' : Fin n → Pile F}

variable {u₀ u₁ : Bank.Old F n} {src : Meter.Source F n}


open NR15.Root.High NR15.Root.High.Logbook
local notation "A₀" => Old.area n f
local notation "C" => Logbook.count
set_option maxHeartbeats 750000

theorem Shows.height (q : Shows f Z t a h) (x₀ : i ∈ Z) :
    C f i t = (h i).2.1 := by
  rw [Logbook.count,q i x₀,Logbook.length]

theorem pinned (s : Archive n f u₀.owner u₀.pile) {g : Bank.Page}
    (q : Meter.Step src u₀ u₁ g i) (m : j ∈ A₀ k) (z : j ∈ Slope.cell u₀ i)
    (t₀ : C f j k < (u₀.pile j).2.1) (w : i ∉ A₀ k) :
    C f j k < (u₁.pile j).2.1 := by
  obtain ⟨r,p,_,v⟩ := q.slot.actual
  have a : j ∈ Bank.area r := v ▸ z
  have u : i ∈ Bank.area r := by rw [← v];exact rfl
  obtain ⟨_,l,_,b⟩ := drop_open p.divided j (Nat.ne_of_gt a)
  have b₀ := (drop_open p.divided i (Nat.ne_of_gt u)).2.2.2
  obtain ⟨t,h,e⟩ := s.fetch i
  have h₀ := e.height (i:=j) z
  have t₁ : k < t := lt_of_not_ge fun v₀ => t₀.not_ge (h₀ ▸ Logbook.mono f j v₀)
  have ej := e j z
  rw [Cedar.cons_path b] at ej
  have ei := e i rfl
  rw [Cedar.cons_path b₀] at ei
  obtain ⟨a₁,g₁,v₁,k₁⟩ := h.form.locate (i:=j) h.bound ej
  obtain ⟨a₂,g₂,v₂,k₂⟩ := h.form.locate (i:=i) h.bound ei
  have a₃ : a₁ = a₂ := h.form.unique h.bound g₁ g₂
    (k₁.trans ((congrArg Fin.val (show u₀.owner j = u₀.owner i from z)).trans k₂.symm))
  subst a₂
  have r₀ : k < a₁ := by
    rcases lt_trichotomy k a₁ with c|c|c
    · exact c
    · exact (w (c.symm ▸ v₂)).elim
    exact (Set.disjoint_left.mp (g₁.end_at k c t₁) v₁ m).elim
  have r₁ := Logbook.inc m r₀
  have r₂ := Logbook.inc v₁ g₁.bound
  rw [h₀] at r₂
  rw [l]
  change C f j k < (u₀.pile j).2.1 - 1
  omega


end NR15.Pine
