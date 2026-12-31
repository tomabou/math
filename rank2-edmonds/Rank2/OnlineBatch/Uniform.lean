import Rank2.OnlineBatch.Meeting
import Rank2.Large.Stage
import Rank2.Online.Stages

/-! One uniform assignment of all resources. The two external
procedures are the same families at every shape, including all
measurements of the bordered tester. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192
namespace Rank2.Online.Batch
open Large Large.Batch Listing Polynomial
open OnlineLocal.Border
variable {Q l k c a : ℕ}

structure Schedule (Q l : ℕ) where
  {G : ℕ}
  {R : ℕ[X]}
  {Z : ℕ[X]}
  device : ∀ d m r, l*width m^2 ≤ d → r=Scale.size Q m → Resources d m r G R Z

structure Uniform (s : Schedule Q l) (k : ℕ) where
  supply : ∀ d m r h e, FactoryEC (s.device d m r h e) k

structure Realized (s : Schedule Q l) (f : ToolsPlan) (g : OnlineMerge.Align) : Prop where
  test : ∀ d m r h e n (J : Type) [Fintype J] [Address J],
    (s.device d m r h e).core.tester.build n J = tested (f d n) J
  merge : ∀ d m r h e n,
    (s.device d m r h e).core.merge.merge n = g d n 3
  align : ∀ d m r h e n u,
    (s.device d m r h e).shared.align n u = g d n u

end Rank2.Online.Batch
