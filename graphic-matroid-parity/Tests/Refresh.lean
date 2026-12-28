import GMP.Refresh

namespace GMP.Refresh.Examples

def changes : Finset (Fin 4) := {1,3}

#guard mix changes (fun _ => 0) (fun _ => 1) 0 = 0
#guard mix changes (fun _ => 0) (fun _ => 1) 1 = 1
#guard mix changes (fun _ => 0) (fun _ => 1) 2 = 0
#guard mix changes (fun _ => 0) (fun _ => 1) 3 = 1
#guard shade id 1 4 1 = false
#guard shade id 1 4 2 = true
#guard shade id 1 4 4 = true
#guard shade id 4 1 5 = false

#print axioms active
#print axioms tree_uses
#print axioms Frame.route
#print axioms Frame.swaps
#print axioms Swaps.regular
#print axioms Swaps.residual
#print axioms initial_frame
#print axioms dictionary
#print axioms physical_cut
#print axioms GMP.Panels.FrozenChart.Bag.pivot
#print axioms GMP.Panels.FrozenChart.Bag.regular_K
#print axioms GMP.Panels.FrozenChart.Bag.lookup_entry
#print axioms GMP.Panels.FrozenChart.Bag.tree_residual
#print axioms GMP.Panels.FrozenChart.Bag.evaluated

end GMP.Refresh.Examples
