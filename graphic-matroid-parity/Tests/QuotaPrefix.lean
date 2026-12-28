import Tests.FourStars
import GMP.Screen.Exact

namespace GMP.FourStars

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem hops : Screen.totalDepth (31,data) 21 21 = 44 := by decide +kernel

#print axioms hops

theorem prefix_price : (Screen.front.eval (31,data)).2.length + 2 = 3094 := by
  have bill := Screen.exact_price G
  have eq : GMP.encode G = (31,data) := Endpoints.roundtrip _
  simp only [eq,reverse_mask,hops,decode_mask,endpoints.2.2.2.1] at bill
  exact bill

#print axioms prefix_price
end GMP.FourStars
