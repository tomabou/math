import FastLDMI.Window.Warm.Mark

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}

structure Marks (V : Type) where
  slot : V → ℕ
  key : V → Option V
  point : V → ℕ

namespace Marks
variable {u : Marks V}

def rep (u : Marks V) := leader u.key

def writeSlot (n : ℕ) (_ : V) (_ : ℕ) : Result ℕ := ⟨n,steps [.read,.write]⟩

def register [DecidableEq K] (u : Marks V) (d : Desk V K) (z : Trace V)
    (m : V → V) (f : V → K) (i : V) (l : List V) :=
  let x := Desk.patch (writeSlot (z.stamp i)) l u.slot
  let y := pickFirst (peek d z m f i) l
  (⟨{u with slot := x.value,key := Function.update u.key i y.value},
      x.cost+y.cost+steps [.read,.read,.read,.read,.read,.read,.jump,.read,.write,
      .read,.read,.read,.read,.read,.read,.jump,.read,.write,.read,.read,.read,.write,
      .read,.read,.read,.write]⟩ : Result (Marks V))

theorem put (u : Marks V) (v : Strip s t l) (w : s.Valid M) (x : Persists s t) (i : V) (F : Roster V K) :
    F.Slice s t i u.slot (Desk.patch (writeSlot (F.stamp i)) l u.slot).value := by
  have y := Desk.patch_value (f := writeSlot (F.stamp i)) (fun _ _ => rfl) l u.slot
  have z (j) (h : 0 < s.stamp j) : j ∉ l :=
    fun m => ((v.mem _).mp m).not_ge (by
      rw [x.stamp _ h]; exact w.book.bound (some j))
  refine ⟨?_,?_⟩
  · intro j a; rw [y,if_neg (z j a)]
  intro j a
  rw [y,if_pos ((v.mem _).mpr a)]; rfl

theorem chosen {a : Option V} (u : Marks V)
    (v : Strip s t l) (x : Persists s t) (p : F.Ready D)
    (h : F.Phase s n P u.slot u.rep) (z : F.FirstUp n i)
    (w : Settled M t (P ∪ F.grant i))
    (y : Marked t.stamp (fun j => t.readout (F.read i) j ≠ 0) l a) :
    F.Receive t i u.rep (leader (Function.update u.key i a)) := by
  cases a with
  | none =>
    obtain ⟨j,m,k⟩ := h.enters x z p w
    exact (y _ ((v.mem _).mpr m) k).elim
  | some j =>
    refine ⟨?_,?_,?_,?_⟩
    · intro k r; simp [leader,rep,r]
    · simp [leader]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) ((v.mem _).mp y.1)
    · simpa [leader] using y.2.1
    intro k m b
    simpa [leader] using y.2.2 k ((v.mem _).mpr (h.unseen x z k m b)) b

end Marks

end
end FastLDMI.Gliding
