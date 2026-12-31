import Rank2.Internal.Guard
import Rank2.Internal.Residual

/-! Simultaneous preservation of all live endpoints and tree edges.
Only a linear number of constant-degree conditions is needed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Pencil Transfer
open Forest (Tree)
open Polynomial

variable {m : ℕ} {K : Type} [Field K] {s : Support m} {T : Tree s}
    {r i j : Fin m} {x : K} {a : Left m K} {b : Right m K} {B S : Mid m K} {u : Fin m → K}

theorem regular_guard (B : Mid m K) (r : Fin m) :
    Guard (fun x => regular B (scales (spike r x))) 2 := by
  have h : eval 0 (denominator B r 0) ≠ 0 := den_regular.mpr (resolves_origin B r).regular
  exact (Guard.of_sample (den_bound ..) h).imp (fun _ he => den_regular.mp he)

theorem endpoint_guard (a : Left m K) (B : Mid m K) (b : Right m K) (r : Fin m) :
    Guard (fun x => regular B (scales (spike r x)) →
      ∀ i, (row a i ≠ 0 → row (moveL B (step B r x) a) i ≠ 0) ∧
        (col b i ≠ 0 → col (rhs B b r x) i ≠ 0)) (2*m*6) := by
  have hx := Guard.every (I := Line m) (a := fun q x =>
      (eval 0 (lhsPoly a B r q) ≠ 0 → eval x (lhsPoly a B r q) ≠ 0) ∧
      (eval 0 (rhsPoly B b r q) ≠ 0 → eval x (rhsPoly B b r q) ≠ 0))
    (fun q => (Guard.preserve (lhs_bound q) _).band (Guard.preserve (rhs_bound q) _))
  rw [show Fintype.card (Line m) = 2*m by simp [Line,Nat.mul_comm]] at hx
  refine hx.imp ?_
  intro y hy hr i
  have h₀ := resolves_origin B r
  have hd : eval 0 (denominator B r 0) ≠ 0 := den_regular.mpr h₀.regular
  constructor
  · intro h e
    apply h
    ext p q
    cases p
    by_contra hn
    have hh := (hy (i,q)).1 (by
      rw [lhs_eval h₀]
      simpa [moveL] using mul_ne_zero hd hn)
    rw [lhs_eval (of_regular hr)] at hh
    exact hh (by rw [show moveL B (res B (scales (spike r y))) a () (i,q) = 0 from
      congrFun (congrFun e ()) q,mul_zero])
  · intro h e
    apply h
    ext p q
    cases q
    by_contra hn
    have hh := (hy (i,p)).2 (by
      rw [rhs_eval h₀]
      simpa [moveR] using mul_ne_zero hd hn)
    rw [rhs_eval (of_regular hr)] at hh
    exact hh (by rw [show moveR B (res B (scales (spike r y))) b (i,p) () = 0 from
      congrFun (congrFun e p) (),mul_zero])

theorem edge_guard (B : Mid m K) (b : Right m K) (r i j : Fin m) :
    Guard (fun x => regular B (scales (spike r x)) → wedge B b i j ≠ 0 →
      wedge (moved B r x) (rhs B b r x) i j ≠ 0) 9 := by
  refine (Guard.preserve (edge_bound (B := B) (b := b) (r := r) (i := i) (j := j)) 0).imp ?_
  intro x hx hr hh
  have h₀ := resolves_origin B r
  have hd : eval 0 (denominator B r 0) ≠ 0 := den_regular.mpr h₀.regular
  have he := hx (by rw [edge_eval h₀]; simpa [advance,moveR] using mul_ne_zero (pow_ne_zero 3 hd) hh)
  rw [edge_eval (of_regular hr)] at he
  exact right_ne_zero_of_mul he

theorem tree_guard (T : Tree s) (B : Mid m K) (b : Right m K) (r : Fin m) :
    Guard (fun x => regular B (scales (spike r x)) → T.Oriented B b →
      T.Oriented (moved B r x) (rhs B b r x)) (m*18) := by
  have hh := Guard.every (I := Fin m) (a := fun i x =>
    (regular B (scales (spike r x)) → wedge B b (T.parent i) i ≠ 0 →
      wedge (moved B r x) (rhs B b r x) (T.parent i) i ≠ 0) ∧
    (regular B (scales (spike r x)) → wedge B b i (T.parent i) ≠ 0 →
      wedge (moved B r x) (rhs B b r x) i (T.parent i) ≠ 0))
    (fun i => (edge_guard B b r (T.parent i) i).band (edge_guard B b r i (T.parent i)))
  rw [Fintype.card_fin] at hh
  refine hh.imp ?_
  intro x hx hr ht k hk hn
  have he := ht k hk hn
  simp only [orient_eq] at he ⊢
  exact ⟨(hx _).1 hr he.1,(hx _).2 hr he.2⟩

theorem safe_guard (h : Safe T B b) (r : Fin m) :
    Guard (fun x => Domain T B b r x ∧
      Active (moveL B (step B r x) (T.predicted B b)) (rhs B b r x) s) (2+30*m) := by
  have hh := (regular_guard B r).band ((endpoint_guard (T.predicted B b) B b r).band
    (tree_guard T B b r))
  refine (hh.mono (by omega : 2 + (2*m*6 + m*18) ≤ 2+30*m)).imp ?_
  intro x hx
  have he := hx.2.1 hx.1
  have live : Forest.Live s (rhs B b r x) := fun i hi => (he i).2 (h.live i hi)
  exact ⟨⟨hx.1,live,hx.2.2 hx.1 h.edges⟩,fun i hi => ⟨(he i).1 (h.active i hi).1,live i hi⟩⟩

end Rank2.Internal.Bridge
