import GMP.Tour.Read
import GMP.Tour.Arrange

/-!
# Breakpoints of a composite translation

Take the original starts of the first map and pull the starts of the
second map back through the first inverse. These two lists suffice: at
any other position the first map and then the second map both advance
by one. Their concatenation has exactly the sum of the two lengths.
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

def crossing (a b : Atlas) (bits n i : ℕ) :=
  branch (Cost.lt i n)
    (fun _ =>
      Cost.bind (Cost.read a.1 i (0,0,0)) fun t =>
      Cost.bind (travel b.1 bits t.2.1) fun y => ret (t.1,y))
    (fun _ =>
      Cost.bind (Cost.sub i n) fun j =>
      Cost.bind (Cost.read b.1 j (0,0,0)) fun t =>
      Cost.bind (travel a.2 bits t.1) fun x => ret (x,t.2.1))

def points (a b : Atlas) (bits : ℕ) :=
  Cost.bind (size a.1) fun n =>
  Cost.bind (size b.1) fun m =>
  Cost.bind (Cost.add n m) fun k =>
  fill (0,0) k (crossing a b bits n)

section Syntax

variable {E F : Type} [Field F] [DecidableEq F] {a b : E → Atlas} {bits n i : E → ℕ}

theorem checkedCrossing (ha : View F a) (hb : View F b) (ht : View F bits)
    (hn : View F n) (hi : View F i) :
    Checked F (fun z => keep z (crossing (a z) (b z) (bits z) (n z) (i z))) := by
  have pair : Scalar F (ℕ × ℕ) := .pair .index .index
  have cell : Scalar F Tile := .pair .index pair
  unfold crossing
  apply branchKeep
  · exact .idx .lt hi hn
  · apply letKeep
    · exact .read cell (.fst ha) hi (.lit cell (0,0,0))
    have run := checkedTravel (E := E × Tile) (.comp (.fst .arg) (.fst hb))
      (.comp (.fst .arg) ht) (.fst (.snd (.snd .arg)))
    have mv : Move F (fun z : (E × Tile) × ℕ => (z.1.1,z.1.2.1,z.2)) := by certify_cost
    exact .pipe run (.value mv)
  · apply letKeep
    · exact .idx .sub hi hn
    apply letKeep
    · exact .read cell (.fst (.comp (.fst .arg) hb)) (.snd .arg) (.lit cell (0,0,0))
    have run := checkedTravel (E := (E × ℕ) × Tile) (.comp (.fst (.fst .arg)) (.snd ha))
      (.comp (.fst (.fst .arg)) ht) (.fst (.snd .arg))
    have mv : Move F (fun z : ((E × ℕ) × Tile) × ℕ => (z.1.1.1,z.2,z.1.2.2.1)) := by certify_cost
    exact .pipe run (.value mv)

theorem checkedPoints (ha : View F a) (hb : View F b) (ht : View F bits) :
    Checked F (fun z => keep z (points (a z) (b z) (bits z))) := by
  unfold points
  apply letKeep
  · exact .size (.fst ha)
  apply letKeep
  · exact .size (.fst (.comp (.fst .arg) hb))
  apply letKeep
  · certify_cost
  let D := ((E × ℕ) × ℕ) × ℕ
  have src : View F (fun z : D × ℕ => z.1.1.1.1) := by certify_cost
  have inner := checkedCrossing (.comp src ha) (.comp src hb) (.comp src ht)
    (.snd (.fst (.fst (.fst .arg)))) (.snd .arg)
  have sc : Scalar F (ℕ × ℕ) := .pair .index .index
  have work := checkedGenerate (E := D)
    (g := fun z => crossing (a z.1.1.1) (b z.1.1.1) (bits z.1.1.1) z.1.1.2)
    sc (.snd .arg) (.lit sc (0,0)) inner
  exact .output work (.split (.comp .fst (.comp .fst .fst)) .arg)

end Syntax

variable {a b : Atlas} {f g u v : ℕ → ℕ} {L bits i j : ℕ} {p : Points}

theorem left_cross (h : Movement L f g a) (k : Movement L u v b)
    (small : b.1.size ≤ 2^bits) (hi : i < a.1.size) :
    let z := crossing a b bits a.1.size i
    z.1 = (start a.1 i,u (f (start a.1 i))) ∧ z.2 ≤ 18+12*bits := by
  have val := h.forward.output _ hi
  have lt := h.perm.forward _ (h.forward.bound _ hi)
  rw [← val] at lt
  obtain ⟨eq,c⟩ := travel_spec k.forward small lt
  have rd : Cost.read a.1 i (0,0,0) = ((start a.1 i,target a.1 i,len a.1 i),1) := rfl
  rw [val] at eq
  simp [crossing,branch,Cost.lt,hi,Cost.bind,rd,ret,eq,val]
  rw [val] at c
  omega

theorem right_cross (h : Movement L f g a) (k : Movement L u v b)
    (small : a.1.size ≤ 2^bits) (hj : j < b.1.size) :
    let z := crossing a b bits a.1.size (a.1.size+j)
    z.1 = (g (start b.1 j),u (start b.1 j)) ∧ z.2 ≤ 18+12*bits := by
  obtain ⟨eq,c⟩ := travel_spec h.backward (h.size ▸ small) (k.forward.bound _ hj)
  have rd : Cost.read b.1 j (0,0,0) = ((start b.1 j,target b.1 j,len b.1 j),1) := rfl
  simp [crossing,branch,Cost.lt,Cost.bind,Cost.sub,rd,ret,eq,k.forward.output _ hj]
  omega

structure Combined (a b : Atlas) (f g u : ℕ → ℕ) (p : Points) : Prop where
  size : p.size = a.1.size+b.1.size
  left : ∀ i < a.1.size, point p false i = (start a.1 i,u (f (start a.1 i)))
  right : ∀ j < b.1.size, point p false (a.1.size+j) = (g (start b.1 j),u (start b.1 j))

theorem points_spec (h : Movement L f g a) (k : Movement L u v b)
    (sa : a.1.size ≤ 2^bits) (sb : b.1.size ≤ 2^bits) :
    let z := points a b bits
    Combined a b f g u z.1 ∧ z.2 ≤ 9+(a.1.size+b.1.size)*(25+12*bits) := by
  have cost (i : ℕ) (hi : i < a.1.size+b.1.size) :
      (crossing a b bits a.1.size i).2 ≤ 18+12*bits := by
    by_cases left : i < a.1.size
    · exact (left_cross h k sb left).2
    have eq : i = a.1.size+(i-a.1.size) := by omega
    rw [eq]
    exact (right_cross h k sa (by omega)).2
  obtain ⟨sz,item,c⟩ := fill_spec (0,0) cost
  simp only [points,Cost.bind,Cost.size,Cost.add]
  refine ⟨⟨sz,?_,?_⟩,?_⟩
  · intro i hi
    rw [point,item _ (by omega)]
    exact (left_cross h k sb hi).1
  · intro j hj
    rw [point,item _ (by omega)]
    exact (right_cross h k sa hj).1
  rw [show 25+12*bits = 18+12*bits+7 by omega]
  omega

end GMP.Tour
