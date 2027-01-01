import FastLDMI.Audit.MatrixLoops.Product
import FastLDMI.Audit.Coefficients

/-! # Coefficient conversion paid on each matrix call -/

namespace FastLDMI.Audit.MatrixLoops
open MM

variable {F A : Type} {m n k a b c r : ℕ}

theorem conversion [CommRing F] (w : Tables ℤ a b c r) (x : A) :
    execute (Program.load (F := F) w).code x =
      ⟨liftTables F w,Coefficients.fee w⟩ := by
  rw [execute_exact]
  exact Coefficients.conversion w x

theorem conversion_positive (w : Tables ℤ a b c r) : 0 < Coefficients.fee w := by
  unfold Coefficients.fee
  omega

section
variable [Zero F] [One F] [Add F] [Sub F] [Mul F]

/-- Use the height and time of the computed stack. The two pads, recursive
kernel, final crop and all the surrounding fixed transfers remain visible. -/
theorem seed_bill (s : Seed) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :
    let d := Dimensions.build s.a s.b s.c s.base s.base_ge N
    let h := d.value.height
    (s.run N X Y).cost = d.cost + 3 + Coefficients.fee s.tables +
      Counts.pad k (s.a^h) (s.c^h) + Counts.pad n (s.c^h) (s.b^h) +
      Counts.kernel s.a s.b s.c s.rank h + Counts.crop (s.b^h) m n + 9 := by
  simp only [Seed.cost_eq,Dimensions.build_cost,Counts.full,Coefficients.startup]
  omega

theorem seed_paid (s : Seed) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :
    Coefficients.fee s.tables < (s.run N X Y).cost := by
  rw [seed_bill]
  omega

end

theorem product_task [CommRing F] (s : Seed) (N : ℕ) (X : Mat F m k)
    (Y : Mat F k n) (Z : Mat F m n) (t : ℕ) :
    s.productTask N (X,Y) Z t ↔ multiply s N X Y = ⟨Z,t⟩ := by
  rw [multiply_exact]
  rfl

theorem product_paid [CommRing F] {s : Seed} {N : ℕ} {x : Inputs F m n k}
    {Z : Mat F m n} {t : ℕ} (u : s.productTask N x Z t) :
    Coefficients.fee s.tables < t := by
  have q := seed_paid s N x.1 x.2
  rw [show s.run N x.1 x.2 = ⟨Z,t⟩ from u] at q
  exact q

variable [Field F]

/-- The selected seed belongs to the very index computed by the charged
search, including when zero rows or an empty inner dimension are supplied. -/
theorem bank_paid (d : Bank) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :
    let i := Bank.choose d.steps N k
    i.cost + 3 + Coefficients.fee (d.seeds i.value).tables < (d.run N X Y).cost := by
  have h := seed_paid (d.seeds (Bank.choose d.steps N k).value) N X Y
  simp only [Bank.run]
  omega

theorem chosen_paid {d : Bank} {N : ℕ} {x : Inputs F m n k}
    {Z : Mat F m n} {t : ℕ} (u : d.task N x Z t) :
    let i := Bank.choose d.steps N k
    i.cost + 3 + Coefficients.fee (d.seeds i.value).tables < t := by
  have q := bank_paid d N x.1 x.2
  rw [show d.run N x.1 x.2 = ⟨Z,t⟩ from u] at q
  exact q

end FastLDMI.Audit.MatrixLoops
