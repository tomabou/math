import Rank2.UniformDense.Schur

/-! Write the two ordinary, row-indexed matrices. The right panel
can refer directly to the rows produced by the pivot procedures. -/
set_option autoImplicit false
namespace Rank2.UniformDense
variable {α β : Type} {w w' b b' n k r : ℕ}
open Audit.Dense
variable {K : Type} [Field K] {g : Gauge K} {m p : ℕ}
variable {a a' : Reader K n p} {A : Block n p K} {h h' : K → ℕ}
variable {d e : Corner n p} {s t : Strip K n p}

abbrev Pair (K : Type) (n p : ℕ) := Grid K n 2 × Grid K 2 p

def panels (z : Pair K n p) : Panels n p K := (block z.1,block z.2)

/-- Zero index, comparison and branch, strip field, then an indexed read. -/
def emitU (h : K → ℕ) (s t : Strip K n p) (i : Fin n) (k : Fin 2) : Run K :=
  tick 4 <| if k=0 then load h s.col i else load h t.col i

/-- Return a row handle instead of copying p cells. -/
def emitV (s t : Strip K n p) (k : Fin 2) : Run (Vector K p) :=
  if k=0 then .step s.row 5 else .step t.row 5

def write (h : K → ℕ) (s t : Strip K n p) : Run (Pair K n p) :=
  pass (fill fun i => fill (emitU h s t i)) fun u =>
  pass (fill (emitV s t)) fun v =>
    .step (u,v) 4

def writeW (n : ℕ) := fillW n (fillW 2 7)+4+(fillW 2 5+4+4)

theorem CorrectStrip.emitU_ok (hs : CorrectStrip g b A d s)
    (ht : CorrectStrip g (stage b) (rest A d) e t) (i : Fin n) (k : Fin 2) :
    Post (emitU (height g) s t i k) 7 (ceiling b) (fun x => x=U A d e i k) := by
  unfold emitU U
  rw [Matrix.of_apply]
  split
  · exact ((load_ok s.col i (hs.col i).1 (hs.col i).2).tick 4).mono le_rfl
      (by unfold ceiling;omega)
  exact ((load_ok t.col i (ht.col i).1 (ht.col i).2).tick 4).mono le_rfl
    (by unfold ceiling stage;omega)

theorem CorrectStrip.emitV_ok (hs : CorrectStrip g b A d s)
    (ht : CorrectStrip g (stage b) (rest A d) e t) (k : Fin 2) :
    Post (emitV s t k) 5 0 (fun y => ∀ j, y.get j=V A d e k j) := by
  unfold emitV
  split
  next hk =>
    refine ⟨fun j => ?_,le_rfl,le_rfl⟩
    simpa only [V,Matrix.of_apply,ite_eq_left hk,Run.step] using (hs.row j).1
  next hk =>
    refine ⟨fun j => ?_,le_rfl,le_rfl⟩
    simpa only [V,Matrix.of_apply,ite_eq_right hk,Run.step] using (ht.row j).1

theorem CorrectStrip.write_ok (hs : CorrectStrip g b A d s)
    (ht : CorrectStrip g (stage b) (rest A d) e t)
    (hA : A.rank ≤ 2) (hd : Found A d) (he : Found (rest A d) e) :
    Post (write (height g) s t) (writeW n) (ceiling b)
      (fun z => Pieces g (ceiling b) A (panels z)) := by
  unfold write writeW
  apply Post.mono (b:=max (ceiling b) (max 0 0)) _ le_rfl (by omega)
  apply (fill_ok (fun i => fill_ok (hs.emitU_ok ht i))).pass
  intro u hu
  apply (fill_ok (hs.emitV_ok ht)).pass
  intro v hv
  refine ⟨?_,le_rfl,le_rfl⟩
  change Pieces g (ceiling b) A (block u, block v)
  have hlu : block u=U A d e := Matrix.ext hu
  have hlv : block v=V A d e := Matrix.ext hv
  rw [hlu,hlv]
  refine ⟨factors hA hd he,?_,?_⟩
  · intro i k
    change height g (U A d e i k) ≤ _
    unfold U
    rw [Matrix.of_apply]
    split
    · exact (hs.col i).2.trans (by unfold ceiling;omega)
    exact (ht.col i).2.trans (by unfold stage ceiling;omega)
  intro k j
  change height g (V A d e k j) ≤ _
  unfold V
  rw [Matrix.of_apply]
  split
  · exact (hs.row j).2.trans (by unfold ceiling;omega)
  exact (ht.row j).2.trans (by unfold stage ceiling;omega)

omit [Field K] in
theorem write_same (s t : Strip K n p) : Same (write h s t) (write h' s t) := by
  unfold write
  apply Same.pass (fill_same _)
  · intro u
    exact Same.refl _
  intro i
  apply fill_same
  intro k
  unfold emitU
  split <;> exact ⟨rfl,rfl⟩

end Rank2.UniformDense
