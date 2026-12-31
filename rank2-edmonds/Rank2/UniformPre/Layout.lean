import Rank2.UniformPre.Core

/-! Read the three compressed squares by explicit interval arithmetic.
A flattened row or column uses two consecutive interval decodings,
costing a comparison, branch, subtraction and tag per level. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}

def placed (R : Basic m K) : Reduced m K :=
  (fun i j => Assembly.constant R ((flatten m).symm i) ((flatten m).symm j),
   fun k i t => Assembly.cols R ((flatten m).symm i) (k,t),
   fun k t j => Assembly.rows m K (k,t) ((flatten m).symm j))

def test (h : K → ℕ) (i j : Line m) : Run K :=
  let x := if i=j then (1 : K) else 0
  .step x 10 (h x)

/-- The charge includes both decodings, the tag branches and all
projections, as well as the selection of the square. Two direct
encodings accompany an indexed two-dimensional read. -/
def baseCell (h : K → ℕ) (x : Storage K m) (i j : Fin (4*m)) : Run K :=
  tick 42 <| match (flatten m).symm i, (flatten m).symm j with
  | .inl _, _ => UniformDense.zero h
  | .inr r, .inl c =>
    UniformDense.binary h .sub (UniformDense.zero h)
      (UniformDense.read h x.second (stripe m r) (stripe m c))
  | .inr r, .inr c => test h r c

def leftCell (h : K → ℕ) (x : Storage K m) (k : Fin m) (i : Fin (4*m)) (t : Fin 2) : Run K :=
  tick 32 <| match (flatten m).symm i with
  | .inl r => UniformDense.read h x.first (stripe m r) (stripe m (k,t))
  | .inr r => UniformDense.read h x.third (stripe m r) (stripe m (k,t))

def rightCell (h : K → ℕ) (k : Fin m) (t : Fin 2) (j : Fin (4*m)) : Run K :=
  tick 24 <| match (flatten m).symm j with
  | .inl _ => UniformDense.zero h
  | .inr c => test h (k,t) c

variable {x : Storage K m}

theorem test_ok (g : Gauge K) (i j : Line m) :
    Post (test (height g) i j) 10 2 (fun y => y=(1 : Matrix (Line m) (Line m) K) i j ∧
      height g y ≤ 2) := by
  have h : height g (if i=j then (1 : K) else 0) ≤ 2 := by
    split
    · exact height_one g
    exact height_zero g
  exact ⟨⟨Matrix.one_apply.symm,h⟩,le_rfl,h⟩

theorem base_ok (hx : (decoded x).Small g b) (i j : Fin (4*m)) :
    Post (baseCell (height g) x i j) 65 (b+5)
      (fun y => y=(placed (decoded x)).1 i j ∧ height g y ≤ b+5) := by
  have h₀ := (height_zero g).trans (show 2 ≤ b+5 by omega)
  simp only [baseCell,placed,Assembly.constant]
  cases hi : (flatten m).symm i with
  | inl r =>
    cases hj : (flatten m).symm j <;>
      exact ⟨⟨rfl,h₀⟩,by change 42+2 ≤ 65;decide,h₀⟩
  | inr r =>
    cases hj : (flatten m).symm j with
    | inl c =>
      let a := (decoded x).E r c
      have hl : height g a ≤ b := hx.2.1 r c
      have hv : Post (UniformDense.read (height g) x.second (stripe m r) (stripe m c))
          5 b (fun y => y=a) := ⟨rfl,le_rfl,hl⟩
      have hz : Post (UniformDense.zero (height g)) 2 2 (fun y => y=0) :=
        ⟨rfl,le_rfl,height_zero g⟩
      have ht := (UniformDense.binary_ok (g:=g) hz hv .sub).tick 42
      have hb := height_sub (height_zero g) hl
      have hc := height_zero g
      simp only [UniformDense.Binary.eval] at ht
      have he : 0-a = -a := zero_sub a
      exact ⟨⟨ht.val.trans he,ht.val.symm ▸ (hb.trans (by omega))⟩,
        ht.work.trans (by decide),ht.peak.trans (by omega)⟩
    | inr c =>
      have ht := test_ok g r c
      exact ⟨⟨ht.val.1, ht.val.2.trans (by omega)⟩,
        (ht.tick 42).work.trans (by decide),ht.peak.trans (by omega)⟩

theorem left_ok (hx : (decoded x).Small g b) (k : Fin m) (i : Fin (4*m)) (t : Fin 2) :
    Post (leftCell (height g) x k i t) 37 (b+5)
      (fun y => y=(placed (decoded x)).2.1 k i t ∧ height g y ≤ b+5) := by
  simp only [leftCell,placed,Assembly.cols]
  cases (flatten m).symm i with
  | inl r =>
    have hl := (hx.1 r (k,t)).trans (show b ≤ b+5 by omega)
    exact ⟨⟨rfl,hl⟩,le_rfl,hl⟩
  | inr r =>
    have hl := (hx.2.2 r (k,t)).trans (show b ≤ b+5 by omega)
    exact ⟨⟨rfl,hl⟩,le_rfl,hl⟩

theorem right_ok (g : Gauge K) (b : ℕ) (x : Storage K m)
    (k : Fin m) (t : Fin 2) (j : Fin (4*m)) :
    Post (rightCell (height g) k t j) 34 (b+5)
      (fun y => y=(placed (decoded x)).2.2 k t j ∧ height g y ≤ b+5) := by
  simp only [rightCell,placed,Assembly.rows]
  cases (flatten m).symm j with
  | inl r =>
    have h₀ := (height_zero g).trans (show 2 ≤ b+5 by omega)
    exact ⟨⟨rfl,h₀⟩,by change 24+2 ≤ 34;decide,h₀⟩
  | inr c =>
    have ht := test_ok g (k,t) c
    exact ⟨⟨ht.val.1, ht.val.2.trans (by omega)⟩,
      (ht.tick 24).work,ht.peak.trans (by omega)⟩

end Rank2.UniformPre
