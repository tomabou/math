import NR15.Slope.Find

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Slope

open NR53 NR53.Wedge NR53.Front NR53.Phys NR53.Repair NR53.Repair.Actual.Middle
open NR15.Run Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H k d t R o i₀ j₀ : ℕ}
  {i j l : Fin n} {p : Mouth.Scale} {a a₀ a₁ : Bank.Old F n} {χ : Fin n → Bool}
  {g g' u : Fin n → Fin n} {S E : Set (Fin n)} {f m : Mem Bool} {w : Mem ℕ}
  {z z₀ : Pencil F} {x : Cabinet F} {A : Grid F}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {v : Actual.Middle.Layer F n} {ι : Type*} {T : ι → ℝ}
  {root : Fin n → Fin n} {V : ℕ → Fin n → F}
  {Y U : Set (Fin n)} {j₁ : ℕ}

structure Shows (χ : Fin n → Bool) (a : Bank.Old F n) (z : Pencil F) : Prop where
  width : z.dims.1 = n
  side : ∀ i : Fin n, decide (i.val < z.dims.2) = χ i
  pin : ∀ i : Fin n, z.pin i.val = (a.owner i).val
  price : evalAt n z.price = a.price
  stack : Pencil.heap n z = a.pile

def cell (a : Bank.Old F n) (i : Fin n) := bundle a.owner i
def weight (p : Mouth.Scale) (a : Bank.Old F n) (i : Fin n) :=
  Mouth.mass p (cell a i)

structure Hot (p : Mouth.Scale) (Y : Set (Fin n)) (a : Bank.Old F n) (i : Fin n) : Prop where
  hit : i ∈ Y
  live : 0 < (a.pile (a.owner i)).1
  high : p.2.2 < weight p a i

structure Eligible (p : Mouth.Scale) (Y : Set (Fin n)) (a : Bank.Old F n)
    (S : Set (Fin n)) (t : ℕ) (i : Fin n) : Prop extends Hot p Y a i where
  selected : i ∈ S
  next : 3*t < 4*weight p a i

def scan (p : Mouth.Scale) (m f : Mem Bool) (t : ℕ) (z : Pencil F) : Scan F :=
  ((p,m),(f,t),z)

variable (q₀ : Shows χ a z) (m₀ : Handoff.Marked Y m) (f₀ : Handoff.Marked S f)
include q₀ m₀ f₀

theorem tested (p : Mouth.Scale) (t : ℕ) (i : Fin n) :
    test ((scan p m f t z,tally (scan p m f t z)),i.val) = true ↔ Eligible p Y a S t i := by
  have st (i : Fin n) : z.stack i.val = a.pile i := congrFun q₀.stack i
  have w : tally (scan p m f t z) (z.pin i.val) = weight p a i := by
    unfold tally scan
    dsimp only
    rw [q₀.width]
    exact total q₀.pin _ _
  unfold test
  unfold scan at w ⊢
  dsimp only
  rw [w,q₀.pin,st]
  simp only [Bool.and_eq_true,decide_eq_true_eq,m₀ i,f₀ i]
  constructor
  · rintro ⟨⟨⟨⟨v,y⟩,l⟩,h⟩,r⟩
    exact ⟨⟨v,l,h⟩,y,r⟩
  exact fun u => ⟨⟨⟨⟨u.hit,u.selected⟩,u.live⟩,u.high⟩,u.next⟩

theorem located (p : Mouth.Scale) (t : ℕ) :
    let k := locate (scan p m f t z)
    (k = 0 ∧ ∀ i, ¬Eligible p Y a S t i) ∨ (∃ i : Fin n, k=i.val+1 ∧ Eligible p Y a S t i) := by
  intro k
  obtain ⟨h,g⟩ := seek_spec test (scan p m f t z,tally (scan p m f t z)) z.dims.1
  by_cases e : k=0
  · left
    refine ⟨e,fun i l => ?_⟩
    have v : i.val < k := g _ (by rw [q₀.width];exact i.isLt) ((tested q₀ m₀ f₀ _ _ i).mpr l)
    omega
  have u : k ≤ n := (seek_le ..).trans q₀.width.le
  exact .inr ⟨⟨k-1,by omega⟩,by dsimp;omega,(tested q₀ m₀ f₀ _ _ _).mp (h (Nat.pos_of_ne_zero e))⟩

end NR15.Slope
