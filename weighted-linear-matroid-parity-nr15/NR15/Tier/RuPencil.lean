import NR15.Tier.RtLimit
import NR53.TieLabMidPencilSeat

/-! A clock slot clips the scheduling credit only for the test.
Subtract the actual amount from the original credit, and retain the transported grid. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical Branched.Rescan.Period
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h h' : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}

open Phys.Bands Branched.Rescan
variable {δ δ' f₀ f₁ : Fin n → ℕ} {x₀ x₁ : Pencil F} {S : Outline F n}
  {r : Layer F n} {m : ℕ}

open Pencil

def capped (x : Pencil F) (u : ℕ) : Pencil F :=
  (x.1,tab 0 x.dims.1 (fun i => min (x.funds i) u),x.2.2)

def used (x : Pencil F) (u : ℕ) (b : Bool) (R : ℕ) : Pencil F :=
  let a := capped x u
  let y := a.take b R
  (y.1,tab 0 x.dims.1 (fun i => x.funds i - a.hours b i),y.2.2)

def pivotEntry (x : Pencil F) (v : Grid F) (b : Bool) (i j : ℕ) :=
  let k := Front.edge (board x.cabinet v)
  let f := fun i j => k i j + x.coeff b j * k i (x.pin j)
  f i j + x.coeff b i * f (x.pin i) j

def pivot (x : Pencil F) (v : Grid F) (b : Bool) :=
  rectangle x.dims.2 x.dims.1 (pivotEntry x v b)

def move (T R : ℕ) (x : Pencil F × Grid F) :=
  (used x.1 (span T R) (phase R) R,pivot (capped x.1 (span T R)) x.2 (phase R))

def descend (T : ℕ) (z : Cabinet F) (v : Grid F) :=
  scan (seed z T,v) (move T)

theorem loaded_capped (u : LoadedAt x₀ g color p h f₀) (T R : ℕ) :
    LoadedAt (capped x₀ (span T R)) g color p h (allowance T R f₀) := by
  refine ⟨u.width,u.side,u.pin,u.price,u.stack,?_⟩
  funext i
  change tab 0 x₀.dims.1 (fun i => min (x₀.funds i) (span T R)) i.val = _
  rw [u.width,tab_in _ _ i.isLt,u.amount]
  rfl

theorem loaded_used (u : LoadedAt x₀ g color p h f₀)
    (v : Roots root g color p h K M) (T R : ℕ) :
    let f := allowance T R f₀
    let l := nextLayer v (phase R) f
    LoadedAt (used x₀ (span T R) (phase R) R) l.child color l.price
      (dropPile (scheduled h color (phase R) f) h g) (balance l f₀) := by
  have a := loaded_capped u T R
  have y := a.next v (phase R) R
  refine ⟨y.width,y.side,y.pin,y.price,y.stack,?_⟩
  funext i
  change tab 0 x₀.dims.1 (fun i => x₀.funds i - (capped x₀ (span T R)).hours (phase R) i) i.val = _
  rw [u.width,tab_in _ _ i.isLt,u.amount,a.hours]
  rfl

theorem product (r : Layer F n) (K : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    transport r.change K i j =
      K i j + r.scalar j * K i (r.top j) +
      r.scalar i * (K (r.top i) j + r.scalar j * K (r.top i) (r.top j)) := by
  have e (i j : Fin n) : (K * r.changeᵀ) i j = K i j + r.scalar j * K i (r.top j) := by
    change K i ⬝ᵥ (axis F j + r.scalar j • axis F (r.top j)) = _
    rw [dotProduct_add,dot_axis,dotProduct_smul,dot_axis,smul_eq_mul]
  rw [transport,Matrix.mul_assoc]
  change (axis F i + r.scalar i • axis F (r.top i)) ⬝ᵥ (fun k => (K*r.changeᵀ) k j) = _
  rw [add_dotProduct,axis_dot,smul_dotProduct,axis_dot,smul_eq_mul,e,e]

theorem reads_pivot (u : LoadedAt x₀ g color p h f₀)
    (w : Roots root g color p h K M) (r : Rect x₀.cabinet v K) (b : Bool) :
    Reads x₀.dims.2 (pivot x₀ v b) (transport (nextLayer w b f₀).change K) := by
  intro i j e
  rw [pivot,u.width,rectangle_in _ e j.isLt,pivotEntry]
  simp only [u.pin,u.coeff,r.edge,product]
  rfl

theorem advance (u : LoadedAt x₀ g color p h f₀) (v : Roots root g color p h K M)
    (q : Bridge S color T R x₀.saved (vectors n x₀) g p h K) (a : Cursor z T g h f₀ δ) :
    let f := allowance T R f₀
    let y := used x₀ (span T R) (phase R) R
    let r := nextLayer v (phase R) f
    Bridge S color T (R+1) y.saved (vectors n y) r.child r.price
      (dropPile (scheduled h color (phase R) f) h g) (transport r.change K) := by
  let f := allowance T R f₀
  have c := loaded_capped u T R
  have w := divide v (scheduled_select h g color (phase R) f)
  exact q.step (r:=nextLayer v (phase R) f) (w.siblings v) w
    (fun i => (bounded a v R i).trans (min_le_right _ _)) (c.save v _ _)
    (fun _ e => Pencil.saved_prefix _ _ e)
    ⟨c.last v _ R,fun _ e => c.previous v _ e⟩

end NR53.Repair.Actual.Middle.Veil
