import GMP.Locality.GuardCode
import GMP.Locality.Selected

/-!
# Endpoint support in the physical guarded trace

A bounded probe rejected before the directory read pays for no
load. All bounds here use exactly the resulting log, including that
case. The support of the original execution need not be reused.
-/

namespace GMP.Execution.Locality.Guarded

open Ownership

private def bits (F : Type) : Visible F
  | _, .bit => True
  | _, _ => False

variable {F X : Type} [Field F] [DecidableEq F]

theorem physical {p : Code F (ℕ × Array ℕ) (Array Bool)}
    (typed : Typed p (.pair .index (.table .index)) (.table .bit))
    {n : ℕ} {a : Array ℕ} {z : Log (Array Bool)} (run : p.Safe (n,a) z) :
    ∃ s : Finset ℕ, s.card ≤ z.2.count .load ∧ (∀ i ∈ s, i < a.size) ∧
      ∀ b : Array ℕ, a.size = b.size → (∀ i ∈ s, a[i]? = b[i]?) → p.Safe (n,b) z := by
  obtain ⟨f,unique,h⟩ := code (bits F) typed
  rw [unique] at run
  change f (n,a) = z at run
  subst z
  obtain ⟨v,sz,ok⟩ := h (n,a)
  refine ⟨v.filter (· < a.size),(Finset.card_filter_le _ _).trans sz,
    fun _ hi => (Finset.mem_filter.mp hi).2,?_⟩
  intro b size same
  have cells : Agree (bits F) v (.table .index) a b := by
    apply rows (fun h => h) size
    intro i hi
    by_cases e : i < a.size
    · exact same i (Finset.mem_filter.mpr ⟨hi,e⟩)
    have absent := Nat.le_of_not_lt e
    rw [Array.getElem?_eq_none absent,Array.getElem?_eq_none (size.symm.trans_le absent)]
  obtain ⟨out,events⟩ := ok v (fun _ h => h) (n,b) ⟨rfl,cells⟩
  rw [unique]
  change f (n,b) = f (n,a)
  apply Eq.symm
  refine Prod.ext (Array.ext out.size ?_) events
  intro i u w
  exact out.2 _ (.inr trivial) u w

theorem selected {p : GraphicCode} {n m : ℕ}
    (typed : Typed p (.pair .index (.table .index)) (.table .bit))
    (safe : ∀ H : Instance (Fin n) (Fin m),
      H.Feasible (GMP.decode m (p.eval (GMP.encode H)).1))
    (G : Instance (Fin n) (Fin m)) {z : Log (Array Bool)}
    (run : p.Safe (GMP.encode G) z) :
    4*(GMP.decode m z.1).card ≤ z.2.count .load := by
  obtain ⟨s,paid,_,same⟩ := physical typed run
  refine le_trans (Keeps.card (keeps_of_output G _ s ?_)) paid
  intro H cells
  have len := (Endpoints.encode_valid G).1.trans (Endpoints.encode_valid H).1.symm
  have trace : p.Safe (GMP.encode H) z := same _ len cells
  rw [(Code.safe_result trace).1]
  exact safe H

theorem equality [Nontrivial X] {p : Code F (Array X × Array X) Bool} {a : Layout F X}
    (typed : Typed p (.pair (.table a) (.table a)) .bit)
    (test : ∀ u v : Array X, u.size = v.size → ((p.eval (u,v)).1 = true ↔ u = v))
    (x : Array X) {z : Log Bool} (run : p.Safe (x,x) z) :
    x.size ≤ z.2.count .load := by
  let hidden : Visible F := fun _ _ => False
  obtain ⟨f,unique,h⟩ := code hidden typed
  have value (t : Array X × Array X) : (f t).1 = (p.eval t).1 := by
    have atInput : p.Safe t (f t) := by rw [unique]; rfl
    exact (Code.safe_result atInput).1
  rw [unique] at run
  change f (x,x) = z at run
  subst z
  obtain ⟨s,small,ok⟩ := h (x,x)
  apply covers small
  intro i hi
  by_contra miss
  obtain ⟨v,different⟩ := exists_ne x[i]
  let y := x.set i v hi
  have size : x.size = y.size := by simp [y]
  have e : Agree hidden s (.table a) x y :=
    rows (fun h => h) size (unchanged hi v miss)
  have answer : (f (x,x)).1 = (f (x,y)).1 :=
    (ok s (fun _ h => h) (x,y) ⟨.refl _ _,e⟩).1
  rw [value,value] at answer
  have same : x = y := (test x y size).mp
    (answer.symm.trans ((test x x rfl).mpr rfl))
  have entry := congrArg (fun w : Array X => w[i]?) same
  rw [Array.getElem?_eq_getElem hi,Array.getElem?_set_self hi] at entry
  exact different (Option.some.inj entry).symm

end GMP.Execution.Locality.Guarded
