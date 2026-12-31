import Rank2.Large.Repro
import Rank2.OnlineBatch.Test

/-! Reference traces account for row name extraction even for empty
matrices. These lower bounds pay for dynamic control on a sparse set. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] [Address I] [Address J]
    [Address T] (B : UniformMM.Config) (n : ℕ)

theorem product_price :
    AtLeast (Ordinal.product B n I J T)
      (1+Fintype.card I+Fintype.card J+Fintype.card T) := by
  intro K _ _ h x
  unfold Ordinal.product Ordinal.matmul
  rw [Ordinal.run_reserve]
  simp only [Ordinal.area,Ordinal.rect,Ordinal.Names.count]
  omega

theorem inverse_price :
    AtLeast (Ordinal.inverse B n I J) (1+Fintype.card I+Fintype.card J) := by
  intro K _ _ h x
  unfold Ordinal.inverse Ordinal.solve
  rw [Ordinal.run_reserve]
  simp only [Ordinal.two,Ordinal.rect,Ordinal.Names.count]
  omega

end Rank2.Online.Batch
