import NR15.Tier.SrDepart

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
   {probe : ℕ → Fin n → F}
open NR53.Wedge.Spin NR53.Phys.Reader NR53.Branched NR53.Branched.Refill
variable {V X Y : Type} [Fintype V] [Fintype X] {pivot : Fin n}
  {times : V → ℤ} {arm : V → Fin n → F} {τ : Reprice.Task X n}
  {q r₀ : Fin n → Y} {π p : Fin n → ℤ} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)} {labels : Mem ℕ} {fees : Mem ℤ}
variable {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)} {g₀ : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
  {file : Refill.File F} {budget : ℕ}
variable {b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z}
  {N : (Fin n → F) →ₗ[F] (Fin n → F)}
open Archive
open NR53.Phys.Reader.Collect
namespace Dual
variable {v v' : View F} {J : Matrix (Fin n) (Fin n) F}
variable {s : View F}
variable {r : Route F n Y} {o l : ℕ} {init : Fin n → ℤ}
open NR53.Phys.Reader.Collect.ByOwner


/-- Keep the actual transporter, which is used on all pending probes. -/
structure Point (τ : Reprice.Task X n) (r : Route F n Y) (a : ℕ) (color : Fin n → Bool)
    (init : Fin n → ℤ) (o : ℕ) (κ : Replace.Packet F) (π p : Fin n → ℤ)
    (G : Matrix (Fin n) (Fin n) F) : Prop where
  table : ∃ β M, ChildrenAt τ (r.owner o) a κ β (r.contact o) G M (r.basis o) π p (r.price o) color
  used : ∀ i, |π i - init i| + (spanAt κ i.val:ℤ) ≤ r.tall o i

theorem Point.check (w : Point τ r a color init o κ π p G) :
    CheckPoint τ r a color init o κ π p := by
  obtain ⟨β,M,b⟩ := w.table
  exact ⟨⟨β,G,M,b⟩,w.used⟩

def focus (r : Route F n Y) (o l : ℕ) :=
  onChildren (r.owner (o+l)) (r.contact o)

def ray (r : Route F n Y) (o l : ℕ) (pivot : Fin n) :=
  center pivot (r.columns o l)

def marked (r : Route F n Y) (o l : ℕ) (pivot : Fin n) :=
  adjusted pivot (r.delay o l) (focus r o l) (r.columns o l)

def stamp (τ : Reprice.Task X n) :=
  padAxes (fun i => (Recording.label τ i).val) 0

def Laid (τ : Reprice.Task X n) (r : Route F n Y) (o l : ℕ) (pivot : Fin n) (a : ℕ)
    (color : Fin n → Bool) (κ : Replace.Packet F) (π p : Fin n → ℤ)
    (G : Matrix (Fin n) (Fin n) F) (z : Cabinet F) :=
  Started τ (r.owner (o+l)) a pivot (r.price o) (r.delay o l) (focus r o l) G
    (r.columns o l) (r.basis o) color κ π p (stamp τ) (padAxes π 0)
    (padAxes (G *ᵥ ray r o l pivot) 0) (r.limit o l) z

theorem joins (h : Segment r color o l pivot) :
    Joining (r.owner o) (r.owner (o+l)) pivot (focus r o l) (r.columns o l) :=
  ⟨fun _ _ t => (h.class_iff le_rfl).mpr (.inl t),only_children _ _,h.confine⟩

theorem arrange (h : Segment r color o l pivot) (w : Point τ r a color init o κ π p G) :
    ∃ z, Laid τ r o l pivot a color κ π p G z := by
  obtain ⟨β,M,e⟩ := w.table
  have v := e.replace (only_inside (joins h).merge)
  exact Screen.start v h.formation (joins h) (fun i => pad_axis _ _ i)
    (fun i => (pad_axis _ _ i).symm) (fun i => pad_axis _ _ i) (r.deadline _ _)

end Dual
end NR15.Small.Screen

