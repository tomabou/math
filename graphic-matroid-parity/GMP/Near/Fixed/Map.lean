import GMP.Near.Fixed.Pipeline

/-!
# A fixed collection of checked scalar subroutine calls

The input is retained by each call. Unlike tabulation of a formula,
the callees may include a binary search or another counted loop.
-/

namespace GMP.Near.Fixed

open GMP.Cost GMP.Reduction.ArrayCode

variable {F E : Type} [Field F] [DecidableEq F] {p : E × ℕ → Run ℕ}

def mapStep (p : E × ℕ → Run ℕ) (i : ℕ) (x : E) (a : Array ℕ) :=
  Cost.bind (p (x,i)) (Cost.write a i)

def map (n : ℕ) (p : E × ℕ → Run ℕ) (x : E) :=
  Cost.bind (alloc n 0) fun a => loop n (fun i => mapStep p i x) a

theorem checkedMapStep (h : Checked F (fun z => keep z (p z))) :
    Checked F (fun z : ℕ × E × Array ℕ => keep z.2.1 (mapStep p z.1 z.2.1 z.2.2)) := by
  have start : Move F (fun z : ℕ × E × Array ℕ => (z.2.2,z.2.1,z.1)) :=
    .comp .unassoc (.comp .swap (.split .arg .swap))
  have save : Move F (fun z : Array ℕ × (E × ℕ) × ℕ => (z.2.1.1,z.1)) :=
    .comp .swap (.split (.comp .fst .fst) .arg)
  exact .pipe (.input start (.frame h))
    (.update .index save (.snd (.fst (.snd .arg))) (.snd (.snd .arg)))

theorem checkedMap (n : ℕ) (h : Checked F (fun z => keep z (p z))) :
    Checked F (fun x => keep x (map n p x)) := by
  have work := checkedLoop (n := fun _ : E => n) (body := mapStep p)
    (.lit .index n) (checkedMapStep h)
  exact .pipe (.extend .index (.lit .index n) (.lit .index 0)) work

theorem map_spec {n c : ℕ} {x : E} (P : ℕ → ℕ → Prop)
    (price : ∀ i < n, P i (p (x,i)).1 ∧ (p (x,i)).2 ≤ c) :
    let z := map n p x
    z.1.size = n ∧ (∀ i < n, P i (load z.1 i)) ∧ z.2 ≤ 3+n*(c+7) := by
  let R := fun i (a : Array ℕ) => a.size = n ∧ ∀ j < i, P j (load a j)
  have init : R 0 (Array.replicate n 0) := ⟨Array.size_replicate,by simp⟩
  have step (i) (hi : i < n) a (ha : R i a) :
      R (i+1) (mapStep p i x a).1 ∧ (mapStep p i x a).2 ≤ c+2 := by
    simp only [mapStep,Cost.bind,Cost.write]
    obtain ⟨ok,cost⟩ := price i hi
    refine ⟨⟨Array.size_setIfInBounds.trans ha.1,?_⟩,by omega⟩
    intro j hj
    rw [load_write _ _ _ _ (hi.trans_eq ha.1.symm)]
    split
    next eq => exact eq ▸ ok
    next ne => exact ha.2 _ (by omega)
  obtain ⟨done,cost⟩ := loop_bound R init step
  simp only [map,Cost.bind,alloc]
  refine ⟨done.1,done.2,?_⟩
  simp only [Nat.mul_add] at cost ⊢
  omega

end GMP.Near.Fixed
