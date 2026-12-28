import GMP.Near.Scale.Volume

/-!
# Setup price of the partition and of the ordinary lists
-/

namespace GMP.Near.Scale

open GMP.Near.Bins GMP.Near.Aggregate

variable {k n R M b t C F : ℕ} {s : Source k} {p : Method k} {r : Aggregate.Axes}
    {N : Network} {z : Depot}

theorem length_charge (hb : 0 < b) (N Z : ℕ) : N+1+Z ≤ mass b N Z :=
  Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (pow_pos hb _)) _

theorem ordinary (hb : 0 < b) (g : Graph) (parts : r.2.2 = b^20) :
    overhead (feed g r) ≤ r.2.1 + 2*mass b (count g+1) g.2.2.size := by
  let N := count g+1
  let Z := g.2.2.size
  have first := length_charge hb N Z
  have second : N*b^80 ≤ mass b N Z := charge hb (by decide)
  change Z+N+r.2.1+N*(r.2.2*r.2.2*r.2.2*r.2.2)+1 ≤ r.2.1+2*mass b N Z
  rw [parts,← pow_add,← pow_add,← pow_add,show (20:ℕ)+20+20+20=80 by decide]
  omega

theorem rectangles (hb : 0 < b) (n R M : ℕ) :
    M*Near.width n + R + 1 ≤ resource n R M b := by
  rw [Nat.add_assoc,resource]
  apply Nat.add_le_add_left
  exact (Nat.le_mul_of_pos_right _ (pow_pos hb 99)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (jump_pos _) 2))

def batch (s : Source k) (r : Aggregate.Axes) (b : ℕ) := s.1.1+r.2.1+rowsCost s b

theorem Parameters.graph (h : Parameters s b) (data : Formed p C s r N)
    (fileOK : Records (feed N.g r) (file z)) :
    Scale.mass b (count N.g+1) N.g.2.2.size ≤ (2*C+2)*rowsCost s b := by
  have result := h.mass data fileOK
  have e : Bins.length z = N.g.2.2.size := fileOK.length
  have a : owners (file z) = count N.g+1 := fileOK.labels.count
  rwa [a,e] at result

theorem Parameters.material (h : Parameters s b) (data : Formed p C s r N)
    (fileOK : Records (feed N.g r) (file z)) (parts : r.2.2 = b^20) (F : ℕ) :
    Aggregate.material s r N C F ≤
      (C*(1+(2*C+2))+F*(1+2*(2*C+2))+1)*batch s r b := by
  let L := batch s r b
  have a : s.1.1+r.2.1+rowsCost s b = L := rfl
  have bnd := (h.graph data fileOK).trans
    (Nat.mul_le_mul_left (2*C+2) (show rowsCost s b ≤ L from Nat.le_add_left _ _))
  have len := (length_charge h.positive _ _).trans bnd
  have rect : s.2.2.size*Near.width s.1.1 + s.1.2.1 + 1 ≤ rowsCost s b := rectangles h.positive _ _ _
  have total : s.1.1+s.2.2.size*Near.width s.1.1+count N.g+s.1.2.1+1 ≤ (1+(2*C+2))*L := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have over : overhead (feed N.g r) ≤ (1+2*(2*C+2))*L := by
    have := ordinary h.positive N.g parts
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2]
    omega
  have pos : 1 ≤ L := by omega
  rw [Aggregate.material,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc C,Nat.mul_assoc F]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ total)
    (Nat.mul_le_mul_left _ over)) pos

end GMP.Near.Scale
