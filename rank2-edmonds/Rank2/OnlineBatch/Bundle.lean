import Rank2.OnlineBatch.Scheme
import Rank2.OnlineLocal.Guard

/-! Closed compilation boundaries for the numerical kernels. A guard
erases the logical code and the mathematical cost parameters. The
interpreter needs the physical scheme and the actual matrix shape. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large

structure Kernel where
  {n : ℕ}
  {w : ℕ}
  {H : ℕ}
  {D : ℕ}
  scheme : Scheme n w H D

end Rank2.Online.Batch
