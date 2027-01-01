import FastLDMI.Audit.Sites.Service
import FastLDMI.Audit.Sites.Dale

/-!
Replace the branch table in `Dale.compute` by a traversal of the actual
descriptors. The constructor premises prescribe both nested calls and
the exact overhead at the list node. `Service` supplies the value and
duration of each arm.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
noncomputable section

variable {U : Type} [DecidableEq U] [Fintype V] [DecidableEq K]
    {C : Crag.Context U V K} {p : V} {X : Card V K} {r : List V}
    {q : V → V} {Q : V → ℤ} {z : Audit.Sparse.Buffer V}
    {Y : Crag.Folio U V K} {w : Axis U}

variable {P : List (Card V K)}

def followFee (a n m t : ℕ) :=
  steps [.read,.jump] + (steps [.read,.jump] + (steps [.read,.jump] +
    (a + steps [.jump] + (n + steps [.jump] + (m + steps [.jump] + t)))))

inductive CompileKeys (z : Audit.Sparse.Buffer V) (w : Axis U) (d : Axis V)
    (C : Crag.Context U V K) (q : V → V) (p : V) (r : List V) (k : ℕ) :
    List (Card V K) → Crag.Folio U V K → ℕ → Prop
  | nil : CompileKeys z w d C q p r k [] (Weir.initial U V K).val
      (steps [.read,.jump]+(Weir.initial U V K).time)
  | cons {X P b Y n Y' m y} : b = flagKey C.star p X →
      Service z w d C q p r k X b.val Y n →
      CompileKeys z w d C q p r k P Y' m →
      y = Weir.join d b.val C.form X.label.site Y Y' →
      CompileKeys z w d C q p r k (X::P) y.val (followFee b.time n m y.time)

theorem CompileKeys.exact (v : Directs P) (a : Named d (labels P))
    (x : CompileKeys z w d C q p r k P Y m) :
    let y := compileRows d C.form (Dale.flag C.star p) (Dale.method w d C q p r k) (labels P)
    y.val = Y ∧ y.time = m := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | @cons X P b Y n Y' m y e t _ g ih =>
    obtain ⟨i,j⟩ := List.forall_mem_cons.mp v
    obtain ⟨h,u⟩ := Named.cons.mp a
    obtain ⟨s,c⟩ := ih j u
    subst b y
    obtain ⟨w,z⟩ := t.exact i h
    simp only [labels,List.map_cons,compileRows,Pulse.bind_val,Pulse.bind_time,
      Pulse.ref_val,Pulse.ref_time,← flag_exact i]
    unfold labels at s c
    rw [s,c,w,z]
    exact ⟨rfl,rfl⟩

theorem compile_keys (z : Audit.Sparse.Buffer V) (w : Axis U) (v : Directs P)
    (a : Named d (labels P)) (i : ∀ X ∈ labels P, Dispatch d C q p r k X) :
    ∃ Y m, CompileKeys z w d C q p r k P Y m := by
  induction P with
  | nil => exact ⟨_,_,.nil⟩
  | cons X P ih =>
    obtain ⟨e,b⟩ := List.forall_mem_cons.mp v
    obtain ⟨n,f⟩ := Named.cons.mp a
    obtain ⟨g,j⟩ := List.forall_mem_cons.mp i
    obtain ⟨Y,m,w'⟩ := ih b f j
    exact ⟨_,_,.cons rfl (service z w e n g) w' rfl⟩

end
end FastLDMI.Audit.Sites
