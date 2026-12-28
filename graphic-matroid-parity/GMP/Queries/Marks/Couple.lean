import GMP.Queries.Marks.Drain

/-!
# Coupling the walk index to a receiver

A single input change updates the index, applies the journal,
and checkpoints the result. The receiver can be instantiated
independently. All three costs are charges to the same invocation.
-/

namespace GMP.Queries.Marks

open GMP.Cost GMP.Structures GMP.Structures.Mutations Net
open Keys (Bit Label)
open Keys.Index (Row Legal)

variable {A Y S B : Type} {M F N h d j c : ℕ} {rate : ℕ → ℕ}
  {u v : Snapshot d A} {s : Network d A}
  {t : Keys.Test (Label d A) Y} {p : Handler (Row A) S}
  {R : S → Multiset (Row A) → Prop}

theorem settled (a : Carries M d s u v) (z : load d s = 0) : u = v := by
  induction d generalizing A with
  | zero => exact Subsingleton.elim (α := Unit) u v
  | succ d ih =>
    rw [load,Nat.add_eq_zero_iff] at z
    rw [Carries] at a
    refine Prod.ext ?_ (ih a.2 z.2)
    have e := a.1.2
    have nil : s.2.1.2.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using z.1)
    rw [nil] at e
    exact replay_unique (.nil _) e

def Coupled (M F N h : ℕ) (d : ℕ) (t : Keys.Test (Label d A) Y) (j : ℕ)
    (R : S → Multiset (Row A) → Prop) (w : Network d A × S) (x : Multiset (Head A)) :=
  load d w.1 = 0 ∧ ∃ u : Snapshot d A, Bounded M d u ∧
    Valid M F N h d t j u w.1 x ∧ R w.2 (tagged d u)

def applyThen (q : Handler A B) (p : Send B S) : Handler A (B × S) :=
  fun z =>
  Cost.bind (frame q (z.1.2,z.1.1,z.2)) fun r =>
  p (r.2,r.1)

def mutate (d : ℕ) (t : Keys.Test (Label d A) Y) (b : A) (p : Handler (Row A) S) :
    Handler (Head A) (Network d A × S) :=
  applyThen (move d t) (drain d b p)

def cost (d a c : ℕ) := rateMove a d + (9*d+overhead d*factor d c)+1

theorem applyThen_checked {q : Handler A B} {p : Send B S}
    (hq : Checked Bit q) (hp : Checked Bit p) :
    Checked Bit (applyThen q p) := by certify_cost

theorem mutate_checked (a : Scalar Bit A) (w : Keys.Index.Works (viewTest t) rate)
    (b : A) (k : Checked Bit p) :
    Checked Bit (mutate d t b p) :=
  applyThen_checked (move_checked a w) (drain_checked a k b d)

theorem factor_poly {f : ℕ → ℕ} (r : Poly f) (d : ℕ) :
    Poly (fun h => factor d (f h)) := by
  induction d generalizing f with
  | zero => exact .const 0
  | succ d ih =>
    exact ((r.add (.const 2)).add (.const 4)).add (ih ((r.add r).add (.const 7)))

theorem cost_poly {f : ℕ → ℕ} (a : Poly rate) (r : Poly f) (d : ℕ) :
    Poly (fun h => cost d (rate h) (f h)) :=
  ((rateMove_poly a d).add ((Poly.const (9*d)).add
    ((Poly.const (overhead d)).mul (factor_poly r d)))).add (.const 1)

def Bank (M F N h : ℕ) (d : ℕ) (t : Keys.Test (Label d A) Y) (j : ℕ)
    (D : Account (Row A) S) : Account (Head A) (Network d A × S) :=
  fun s x k => Coupled M F N h d t j (fun w u => D w u k) s x

theorem pipeline {D : Account (Row A) S} {X : Type} (f : A → List X)
    (w : Keys.Index.Works (viewTest t) rate) (pos : 0 < F) (b : A)
    (l : Funded p (Legal (capacity M d)) D c) :
    Funded (mutate d t b p) (Digit.Dynamic.Legal M F j N f)
      (Bank M F N h d t j D) (cost d (rate h) c) := by
  refine ⟨fun e a => a.shrink e,?_⟩
  rintro ⟨s,q⟩ x y cmd k ⟨zero,u,u₀,v,a⟩ old ok e
  let r := move d t (s,cmd)
  have m := (move_spec (M := M) (j := j) (N := N) (h := h) w pos f u).change v old ok e
  have growth : load d r.1 ≤ overhead d := by
    have g := load_change t s cmd
    change load d s = 0 at zero
    rwa [zero,zero_add] at g
  obtain ⟨now,_,carry,_⟩ := m.1.observe w pos ok
  have act := drain_spec l u₀ carry a b
  let g := drain d b p (r.1,q)
  have kept : g.1.1 = clear d r.1 := act.1
  obtain ⟨i,fresh,tim⟩ := act.2
  refine ⟨i,⟨kept.symm ▸ clear_load d r.1,now,bounded u₀ carry,?_,fresh⟩,?_⟩
  · change Valid M F N h d t j now g.1.1 y
    rw [kept]
    exact clear_spec m.1 carry
  · have tm : r.2 ≤ rateMove (rate h) d := m.2
    have tg : g.2+i ≤ 9*d+load d r.1*factor d c+k := tim
    change r.2+g.2+1+i ≤ _
    have := Nat.mul_le_mul_right (factor d c) growth
    unfold cost
    omega

theorem mutate_spec {X : Type} (f : A → List X)
    (w : Keys.Index.Works (viewTest t) rate) (pos : 0 < F) (b : A)
    (l : Supports p (Legal (capacity M d)) R c) :
    Supports (mutate d t b p) (Digit.Dynamic.Legal M F j N f)
      (Coupled M F N h d t j R) (cost d (rate h) c) := by
  have h := pipeline (h := h) (j := j) (N := N) f w pos b l.funded
  refine ⟨h.smaller,?_⟩
  intro s x y c u v t o
  obtain ⟨i,fresh,tim⟩ := h.change (k := 0) u v t o
  exact ⟨fresh,by omega⟩

end GMP.Queries.Marks
