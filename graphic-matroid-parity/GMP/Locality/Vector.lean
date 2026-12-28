import GMP.Locality.Program

/-!
# Vector equality has a linear load lower bound

Any well-typed program comparing two arrays over a nontrivial type
must issue at least one scalar load per position on equal arrays.
This applies even if arithmetic on individual indices is unbounded.
-/

namespace GMP.Execution.Locality

open Ownership

variable {F X : Type} {all : Visible F} {s : Finset ℕ} {a : Layout F X}

theorem rows {u v : Array X} (hide : ¬ all X a) (size : u.size = v.size)
    (matchAt : ∀ j ∈ s, u[j]? = v[j]?) :
    Agree all s (.table a) u v := by
  refine ⟨size,?_⟩
  intro j seen p q
  have e := matchAt j (seen.resolve_right hide)
  rw [Array.getElem?_eq_getElem p,Array.getElem?_eq_getElem q] at e
  rw [Option.some.inj e]
  exact .refl _ _

theorem covers {n k : ℕ} (small : s.card ≤ k)
    (required : ∀ j, j < n → j ∈ s) : n ≤ k := by
  have h : Finset.range n ⊆ s := fun j hj => required j (Finset.mem_range.mp hj)
  exact (Finset.card_range n).symm.trans_le ((Finset.card_le_card h).trans small)

theorem unchanged {u : Array X} {i : ℕ} (hi : i < u.size) (v : X) (miss : i ∉ s) :
    ∀ j ∈ s, u[j]? = (u.set i v hi)[j]? := by
  intro j hj
  exact (Array.getElem?_set_ne hi (fun eq => miss (eq.symm ▸ hj))).symm

variable [Field F] [DecidableEq F]

/-- On a diagonal input no coordinate can be omitted. The stated
correctness requirement only concerns inputs of the same length. -/
theorem equality [Nontrivial X] {p : Code F (Array X × Array X) Bool}
    (typed : Typed p (.pair (.table a) (.table a)) .bit)
    (test : ∀ u v : Array X, u.size = v.size → ((p.eval (u,v)).1 = true ↔ u = v))
    (x : Array X) :
    x.size ≤ (p.eval (x,x)).2.count .load := by
  let noneVisible : Visible F := fun _ _ => False
  obtain ⟨s,small,ok⟩ := program noneVisible typed (x,x)
  apply covers small
  intro i hi
  by_contra miss
  obtain ⟨v,different⟩ := exists_ne x[i]
  let y := x.set i v hi
  have size : x.size = y.size := by simp [y]
  have e : Agree noneVisible s (.table a) x y :=
    rows (fun h => h) size (unchanged hi v miss)
  have obs : (p.eval (x,x)).1 = (p.eval (x,y)).1 :=
    (ok s (fun _ h => h) (x,y) ⟨.refl _ _,e⟩).1
  have same : x = y := (test x y size).mp
    (obs.symm.trans ((test x x rfl).mpr rfl))
  have entry := congrArg (fun w : Array X => w[i]?) same
  rw [Array.getElem?_eq_getElem hi,Array.getElem?_set_self hi] at entry
  exact different (Option.some.inj entry).symm

end GMP.Execution.Locality
