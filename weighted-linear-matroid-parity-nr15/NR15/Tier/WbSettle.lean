import NR15.Tier.WbPolish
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


variable {q : Fin n → Y} {δ : ℤ} {init : Fin n → ℤ}
open NR15.Small.Screen.Dual Gauge
structure Settled (δ : ℤ) (τ : Reprice.Task X n) (u : Route F n Y) (a : ℕ) (color : Fin n → Bool)
    (init : Fin n → ℤ) (k : ℕ) (κ : Replace.Packet F) (π p : Fin n → ℤ)
    (G : Matrix (Fin n) (Fin n) F) : Prop where
  pair : PairMap τ G
  table : ∃ β D M, Retie.Polished τ (u.owner k) a κ β (u.contact k) D M
    (relabel (u.basis k) G) π p (u.price k) color ∧
    Window (u.price k) p D δ
  used : ∀ i, |π i - init i| + (spanAt κ i.val:ℤ) ≤ u.tall k i





set_option maxHeartbeats 1200000 in
theorem settled (t : Point τ u a color init k κ π p D)
    (w : Window (u.price k) p D δ) :
    Settled δ τ u a color init k (resume κ π) (charges κ π)
      (quotes κ π) (turn τ κ π 1) := by
  let fees := padAxes π 0
  have fee : ∀ i : Fin n, π i = fees i.val := fun i => (pad_axis _ _ i).symm
  obtain ⟨β,M,e⟩ := t.table
  obtain ⟨J,r₀⟩ := e.book
  obtain ⟨γ,c⟩ := trimmed r₀ (Refill.odd _ _) fee e.toll
  let R := trim n κ fees
  let X := axesMap τ R.2.1
  have v : ChildrenAt τ (u.owner k) a R.1 γ (u.contact k) D
      (relabel M X) (relabel (u.basis k) (X*1)) (rawFee n R.2.2) p (u.price k) color :=
    ⟨e.rows,c.costs,e.signs,fun i j b => e.sub _ _ (c.shape.cross b),e.split,e.unit,
      e.price,e.sides,retained (W:=u.basis k) (G:=1) (by rw [relabel_one]; exact e.link) X,_,c.book⟩
  obtain ⟨D',N,h,e₁⟩ := polish_window (fees:=R.2.2) v w (fun _ => rfl)
  refine ⟨c.pair.comp (PairMap.one τ),⟨γ,D',N,h,e₁⟩,?_⟩
  intro i
  have r : |π i - init i| + (spanAt κ i.val:ℤ) ≤ u.tall k i := t.used i
  have l := c.spent i
  have m := abs_sub_le (rawFee n (trim n κ fees).2.2 i) (π i) (init i)
  change |rawFee n (trim n κ fees).2.2 i - init i| + (spanAt (renewed n (trim n κ fees)) i.val:ℤ) ≤ _
  rw [renewed,Retie.len]
  omega


end NR15.Radius
