import NR15.Tier.SrCore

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

variable {owner : Mem ℕ} {tag : Fin n → Y} {w : Mem F}
  {η : Fin n → F}
variable {b₀ : Canvas F} {d₀ : Header}


def shadow (r : Route F n Y) (o l : ℕ) (pivot : Fin n) :=
  lateRow pivot (r.delay o l) (focus r o l)

structure Blueprint (r : Route F n Y) (o l : ℕ) (pivot : Fin n) (k : ℕ)
    (probe : ℕ → Fin n → F) (d : Header) : Prop where
  quote : d.1.1 = r.price o pivot
  length : d.1.2 = r.limit o l
  owner : Owns d.2.2 (r.owner (o+l))
  top : d.2.1.1 < k
  row : d.2.1.2 < k
  src : probe d.2.1.1 = ray r o l pivot
  late : probe d.2.1.2 = shadow r o l pivot

structure Picture (τ : Reprice.Task X n) (r : Route F n Y) (a : ℕ) (color : Fin n → Bool)
    (init : Fin n → ℤ) (o : ℕ) (κ : Replace.Packet F) (π p : Fin n → ℤ)
    (G : Matrix (Fin n) (Fin n) F) (k : ℕ) (probe : ℕ → Fin n → F) (b : Canvas F) : Prop where
  math : Point τ r a color init o κ π p G
  core : Core τ a κ π p b
  panel : Rows a (transport G (r.contact o)) b.board
  trials : b.trials.1 = k
  copied : ∀ j < k, Copied (b.value j) (G *ᵥ probe j)

theorem see (h : Segment r color o l pivot)
    (b : Laid τ r o l pivot a color κ π p G z)
    (e : Picture τ r a color init o κ π p G k probe b₀)
    (w : Blueprint r o l pivot k probe d₀) :
    Saw (b₀.start d₀) z k (marked r o l pivot) (r.contact o) G (ray r o l pivot) probe := by
  obtain ⟨_,_,g⟩ := e.math.table
  have i := e.copied _ w.top
  have j := e.copied _ w.row
  rw [w.src] at i
  rw [w.late] at j
  unfold Laid at b
  have q := e.core.load b.run.input b.run.price i
  have r₁ : b₀.width = n := congrArg Prod.fst e.core.shape
  have r₂ : b₀.height = a := congrArg Prod.snd e.core.shape
  have r₃ : cols z = n := by
    have m := congrArg cols b.run.input
    exact m
  refine ⟨⟨?_,b.bound,e.trials,?_,e.copied⟩,?_,?_⟩
  · change b₀.load _ _ _ = _
    rw [w.quote,w.length]
    exact q
  · change Depicts (rows z) _ _ (table b₀.width b₀.height _ _ _ _)
    rw [r₁,r₂,b.row]
    exact table_depicts e.panel ((joins h).children g.split) w.owner i j
  · change Depicts (rows z) _ _ (window b₀.width b₀.height _ _)
    rw [r₁,r₂,b.row]
    exact window_depicts e.panel i
  rw [r₃,b.row]
  exact (e.core.cap_eq (congrArg Prod.snd q)).symm

end Dual
end NR15.Small.Screen

