import Rank2.UniformPre.Layout

/-! Emit every cell of the reduced instance into ordinary arrays.
The final function-valued interface is just indexing these arrays. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}

def deliver (h : K → ℕ) (x : Storage K m) : Run (Reduced m K) :=
  pass (table (baseCell h x)) fun a =>
  pass (fill fun k => table (leftCell h x k)) fun u =>
  pass (fill fun k => table (rightCell h k)) fun v =>
    .step (graph a,fun i => graph (u.get i),fun i => graph (v.get i)) 16

def deliverW (m : ℕ) :=
  tableW (4*m) (4*m) 65+4+
    (fillW m (tableW (4*m) 2 37)+4+(fillW m (tableW 2 (4*m) 34)+4+16))

theorem deliver_bound (hN : 0 < N) (hm : m ≤ N) : deliverW m ≤ 3000*(N*N) := by
  have h₁ := Nat.le_mul_of_pos_right N hN
  have h₂ := Nat.mul_pos hN hN
  have h₃ := Nat.mul_le_mul hm hm
  unfold deliverW tableW fillW
  ring_nf at h₁ h₂ h₃ ⊢
  omega

theorem deliver_ok {x : Storage K m} (hx : (decoded x).Small g b) :
    Post (deliver (height g) x) (deliverW m) (b+5)
      (fun z => z=placed (decoded x) ∧ Pencil.InputBound g (b+5) z) := by
  let q := placed (decoded x)
  have hA : Post (table (baseCell (height g) x)) (tableW (4*m) (4*m) 65) (b+5)
      (Shows g (b+5) (plain (4*m)) (plain (4*m)) (Matrix.of q.1)) :=
    table_ok (base_ok hx)
  have hU (k : Fin m) : Post (table (leftCell (height g) x k)) (tableW (4*m) 2 37) (b+5)
      (Shows g (b+5) (plain (4*m)) (plain 2) (Matrix.of (q.2.1 k))) :=
    table_ok (left_ok hx k)
  have hV (k : Fin m) : Post (table (rightCell (height g) k)) (tableW 2 (4*m) 34) (b+5)
      (Shows g (b+5) (plain 2) (plain (4*m)) (Matrix.of (q.2.2 k))) :=
    table_ok (right_ok g b x k)
  unfold deliver deliverW
  apply link hA le_rfl
  intro a ha
  apply link (fill_ok hU) le_rfl
  intro u hu
  apply link (fill_ok hV) le_rfl
  intro v hv
  have he : (graph a,fun i => graph (u.get i),fun i => graph (v.get i)) = q :=
    Prod.ext ha.eq (Prod.ext (funext fun i => (hu i).eq) (funext fun i => (hv i).eq))
  have hb : Pencil.InputBound g (b+5) q :=
    ⟨ha.low,fun i j => (hu j.1).low i j.2,fun i j => (hv i.1).low i.2 j⟩
  exact ⟨⟨he,he.symm ▸ hb⟩,le_rfl,Nat.zero_le _⟩

theorem deliver_same (x : Storage K m) (h h' : K → ℕ) :
    Same (deliver h x) (deliver h' x) := by
  have hb (i j : Fin (4*m)) : Same (baseCell h x i j) (baseCell h' x i j) := by
    unfold baseCell
    cases (flatten m).symm i <;> cases (flatten m).symm j <;> exact ⟨rfl,rfl⟩
  have hu (k : Fin m) (i : Fin (4*m)) (t : Fin 2) :
      Same (leftCell h x k i t) (leftCell h' x k i t) := by
    unfold leftCell
    cases (flatten m).symm i <;> exact ⟨rfl,rfl⟩
  have hv (k : Fin m) (t : Fin 2) (j : Fin (4*m)) :
      Same (rightCell h k t j) (rightCell h' k t j) := by
    unfold rightCell
    cases (flatten m).symm j <;> exact ⟨rfl,rfl⟩
  unfold deliver
  apply (table_same hb).pass
  intro a
  apply (fill_same (fun k => table_same (hu k))).pass
  intro u
  apply (fill_same (fun k => table_same (hv k))).pass
  exact fun _ => Same.refl _

end Rank2.UniformPre
