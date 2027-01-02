import NR15.Slope.Next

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
variable {y y₀ y₁ : Panel F}

variable (r₀ : Roots root a.owner χ a.price a.pile a.matrix M)
  (q : Screen χ a y) (h : 0 < (a.pile (a.owner i)).1) (w₀ : a.slots i < H)
include q h w₀

theorem signals : Bank.Add (exposed r₀ i) a.slots (advance r₀ y i H).slots
    (a.slots i) a.rows (advance r₀ y i H).rows := by
  refine ⟨q.uniform,?_,fun j => step_slot r₀ q i j H,step_old r₀ q w₀ h,step_new r₀ q w₀⟩
  rw [domain r₀ i h]
  exact fun j e => q.uniform j i e

theorem release :
    Bank.Release (exposed r₀ i) a (advance r₀ y i H) (page y.1 i.val) (a.slots i) := by
  have d : Division (exposed r₀ i) a.pile (under a χ i) :=
    divide r₀ (scheduled_select ..)
  refine ⟨rfl,rfl,rfl,rfl,rfl,d,(d.refine r₀).2.1,signals r₀ q h w₀,?_,
    flagged r₀ q.board i,?_,origin r₀ q.board i⟩
  · unfold Bank.Solo
    rw [domain r₀ i h]
    exact fun j e k v => Eq.trans (show a.owner j = a.owner i from e)
      (show a.owner k = a.owner i from v).symm
  intro j
  change (exposed r₀ i).hours j ≤ time y.1 i.val
  rw [q.board.cost,hours r₀ i j h]
  split <;> omega

theorem layer :
    Chain.Layer χ (page y.1 i.val) (a.slots i) a (advance r₀ y i H)
      (cell a i) (a.pile (a.owner i)).1 :=
  ⟨⟨_,release r₀ q h w₀,rfl,(domain r₀ i h).symm⟩,(q.board.cost i).symm,⟨i,rfl⟩⟩

theorem view :
    Screen χ (advance r₀ y i H) (stage y i.val H) := by
  have v := opened r₀ q.board i
  exact ⟨⟨v.width,v.side,v.pin,v.price,v.stack⟩,
    (signals r₀ q h w₀).step,fun _ => rfl,fun _ _ => rfl⟩

end NR15.Slope
