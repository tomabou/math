import GMP.Four

namespace GMP.Four.Examples

def q : Quad ℕ := ⟨1,2,3,4⟩
def repeated : Quad ℕ := ⟨1,2,2,1⟩

#guard Scene.fix q (fun v => v % 2 == 1) = Pattern.across
#guard Scene.fix q (fun v => v == 2 || v == 3) = Pattern.reverse
#guard Scene.fix repeated (fun v => v == 1) = Pattern.reverse

#print axioms Support.crossing
#print axioms Scene.Sound.resolve
#print axioms Scene.single
#print axioms Scene.position
#print axioms Scene.comparison
#print axioms Scene.Sound.correct
#print axioms Scene.Seal.move
#print axioms Scene.once

end GMP.Four.Examples
