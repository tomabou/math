import GMP.Hinge.Rep

/-!
# A nontree position contributes a path

An absent name contributes the station marker twice. The invariant
for two slots requires cancellation of any duplicate physical unit.
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Names GMP.Refresh
open GMP.Search.Ordered.Input
open GMP.Panels (FrozenChart)
open UMP.HI Finset Matrix

variable {n m k i j : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {u v : Node n m}
    {rank rank' rot rot' : ℕ → ℕ} {C E : SignalSpace n m}

variable (B : h.Bag) {B' : h.Bag}

open GMP.Panels (atom)
variable {x y : B.Sprig} {w : Four.Support B.Sprig}

variable {q : Four.Quad ℕ}

inductive EndSlot : ℕ → ℕ → SignalSpace n m → Prop
  | empty : EndSlot n n 0
  | used (x : Node n m) (ok : Ground h.roots x) (side : B.basisFlag x = false) :
    EndSlot (endsOf x false) (endsOf x true) (atom x)

structure RowQuad (C : SignalSpace n m) (q : Four.Quad ℕ) : Prop where
  slots : ∃ L R : SignalSpace n m, B.EndSlot q.a q.b L ∧ B.EndSlot q.c q.d R ∧
    C = L + R ∧ (L = R → L = 0)

theorem dot_atom (x : Node n m) (E : SignalSpace n m) :
    atom x ⬝ᵥ E = E x := by
  simp [dotProduct,atom]

theorem atom_distinct (e : atom u = atom v) : u = v := by
  by_contra ne
  have p := congrFun e v
  simp [atom,ne] at p

theorem single_path (day : Tour.Realizes G B.activeAt rot rank)
    (l : ∀ x, E x ≠ 0 → B.basisFlag x = true) (ok : Ground h.roots u)
    (side : B.basisFlag u = false) :
    Four.Path (voice rank E) (endsOf u false) (endsOf u true) ↔
      (B.current *ᵥ E) u ≠ 0 := by
  have z : E u = 0 :=
    not_not.mp (fun nz => Bool.false_ne_true (side.symm.trans (l u nz)))
  rw [B.voice_path day l ok, Pi.add_apply, z, zero_add]

namespace EndSlot

variable {B : h.Bag} (slot : B.EndSlot i j C)

include slot in
theorem path (day : Tour.Realizes G B.activeAt rot rank)
    (l : ∀ x, E x ≠ 0 → B.basisFlag x = true) :
    Four.Path (voice rank E) i j ↔ C ⬝ᵥ B.current *ᵥ E ≠ 0 := by
  cases slot with
  | empty => simp [Four.Path]
  | used x ok side =>
    rw [dot_atom]
    exact B.single_path day l ok side

include slot in
theorem occupied (ne : i ≠ j) :
    ∃ x : Node n m, Ground h.roots x ∧ B.basisFlag x = false ∧
      C = atom x ∧ i = endsOf x false ∧ j = endsOf x true := by
  cases slot with
  | empty => exact (ne rfl).elim
  | used x ok side => exact ⟨x,ok,side,rfl,rfl,rfl⟩

end EndSlot
end GMP.Panels.FrozenChart.Bag

