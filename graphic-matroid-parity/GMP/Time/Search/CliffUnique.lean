import GMP.Time.Search.CliffDecode

/-!
# No event duplication after expanding segment gates
-/

namespace GMP.Search.Cliff

open GMP.Cost GMP.Queries.Digit

namespace Strip

variable {p : Strip} {i j : ℕ} {l : List Zone} {f : Zone → List ℕ}

def Simple (p : Strip) := ∀ i < p.length, ∀ j < p.length, p.node i = p.node j → i = j

theorem Simple.path (u : p.Simple) (i j : ℕ) : (p.path i j).Nodup := by
  have ok : ∀ k, p.keep k = true → k < p.length :=
    fun _ h => (of_decide_eq_true h : _ ∧ _).1
  exact List.Nodup.map_on
    (fun x a y b => u x (ok _ (List.mem_filter.mp a).2) y (ok _ (List.mem_filter.mp b).2))
    ((List.nodup_range' ..).filter _)

theorem Trail.unique (q : p.Trail i l j) (u : p.Simple) (e : p.Expands f) :
    (l.flatMap f).Nodup := by
  rw [q.decode e]
  exact u.path _ _

theorem Expands.nonempty (e : p.Expands f) {z : Zone} (u : p.validZone z) :
    f z ≠ [] := by
  rcases u with ⟨i,h,a,b,_,rfl⟩ | ⟨i,a,_,_,rfl⟩
  · intro n
    have eq := congrArg List.length ((e.span _ _ a b).symm.trans n)
    simp at eq
  rw [e.branch _ a]
  simp

end Strip

end GMP.Search.Cliff

