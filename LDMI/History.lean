import LDMI.Schedule

/-! Execute the subdivisions in descending order. History stores
proofs of nonsingularity for all suffixes, with no runtime log. -/
open Finset
namespace LDMI

def descend {A : Type*} (step : ℕ → A → A) : ℕ → A → A
  | 0, x => x
  | n+1, x => descend step n (step n x)

def ascend {A : Type*} (step : ℕ → A → A) (x : A) : ℕ → A
  | 0 => x
  | n+1 => step n (ascend step x n)

theorem descend_ok {A : Type*} {R : ℕ → A → Prop} {N : ℕ} {step : ℕ → A → A}
    (p : ∀ n < N, ∀ x, R (n+1) x → R n (step n x)) {x : A} (q : R N x) :
    R 0 (descend step N x) := by
  induction N generalizing x with
  | zero => exact q
  | succ n ih =>
    rw [descend]
    exact ih (fun i hi => p i (Nat.lt_succ_of_lt hi)) (p n (Nat.lt_succ_self n) x q)

theorem ascend_ok {A : Type*} {R : ℕ → A → Prop} {N : ℕ} {step : ℕ → A → A}
    (p : ∀ n < N, ∀ x, R n x → R (n+1) (step n x)) {x : A} (q : R 0 x) :
    R N (ascend step x N) := by
  induction N with
  | zero => exact q
  | succ n ih =>
    rw [ascend]
    exact p n (Nat.lt_succ_self n) _ (ih fun i hi => p i (Nat.lt_succ_of_lt hi))

variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {c m : V → V} {u : Wide V K W} {x i j k h b : V} {P J : Finset V}
  {l : V → ℕ} {n t : ℕ}
set_option linter.unusedSectionVars false

def State.subdivide (r : State V K W) (w : Sweep V) (base : V) (f : Frame V)
    (P : Finset V) (c : V → V) (l : V → ℕ) (n : ℕ) (u : Wide V K W) :=
  let b := w.get l base n
  let J := r.d.tail l (n+1) ∩ P
  if b ∈ r.d.pos ∩ P then
    u.divide r.d f c P J b (u.crossing w r.d f c P J b)
  else u

def State.subdivisions (r : State V K W) (w : Sweep V) (base : V) (f : Frame V)
    (P : Finset V) (c : V → V) (l : V → ℕ) (m : V → V) :=
  descend (r.subdivide w base f P c l) (Fintype.card V) (r.first m)

structure History (I : Problem V K W) (r : State V K W) (P : Finset V) (c : V → V)
    (l : V → ℕ) (n : ℕ) (u : Wide V K W) : Prop
    extends Board I r P c (r.d.tail l n ∩ P) u where
  order : Schedule r.d l
  suffix : ∀ t ≥ n, Reg u.A (I.f.wide c P (r.d.tail l t ∩ P))

theorem Dual.tail_anti {d : Dual V W} (e : n ≤ t) : d.tail l t ⊆ d.tail l n := by
  intro i hi
  exact mem_tail.mpr ⟨(mem_tail.mp hi).1,e.trans (mem_tail.mp hi).2⟩

theorem Prepared.history (g : Prepared I r P) (e : Mirror I.f c)
    (s : Schedule r.d l) (hm : Rigid (Edge r.A) P m) :
    History I r P c l (Fintype.card V) (r.first m) := by
  refine ⟨by rw [s.tail_empty,empty_inter]; exact g.first e hm,s,?_⟩
  intro t ht
  have p : r.d.tail l t = ∅ := Subset.antisymm
    ((Dual.tail_anti ht).trans (by rw [s.tail_empty])) (empty_subset _)
  rw [p,empty_inter,Frame.wide_empty]
  exact hm.reg g.old.alt

theorem History.step (g : History I r P c l (n+1) u) (w : Sweep V) (base : V)
    (hn : n < Fintype.card V) :
    History I r P c l n (r.subdivide w base I.f P c l n u) := by
  let b := w.get l base n
  have eq : l b = n := g.order.get w base hn
  simp only [State.subdivide]
  split
  next hb =>
    obtain ⟨a,h⟩ := mem_inter.mp hb
    have sub : r.d.tail l n ∩ P = insert b (r.d.tail l (n+1) ∩ P) := by
      rw [g.order.tail_step eq a]; grind
    have key := g.crossing w a h (by simp [b,eq])
    refine ⟨by rw [sub]; exact key.board,g.order,?_⟩
    intro t ht
    rcases ht.eq_or_lt with e|e
    · subst t; rw [sub]; exact key.board.reg
    have old := I.f.wide_mono c g.sub (inter_subset_inter (Dual.tail_anti
      (show n+1 ≤ t from e) (d := r.d) (l := l)) (Subset.refl P))
    exact (g.suffix _ e).congr fun _ hi _ hj => key.e_old (old hi) (old hj)
  next hb =>
    have sub : r.d.tail l n ∩ P = r.d.tail l (n+1) ∩ P := by
      ext i
      simp only [mem_inter,Dual.mem_tail,g.order.decreasing eq]
      change b ∉ r.d.pos ∩ P at hb
      grind
    refine ⟨by rw [sub]; exact g.toBoard,g.order,?_⟩
    intro t ht
    rcases ht.eq_or_lt with h|h
    · subst t; rw [sub]; exact g.toBoard.reg
    exact g.suffix _ h

abbrev Divided (I : Problem V K W) (r : State V K W) (P : Finset V) (c : V → V)
    (l : V → ℕ) (u : Wide V K W) := History I r P c l 0 u

theorem Prepared.divided (g : Prepared I r P) (e : Mirror I.f c) (s : Schedule r.d l)
    (hm : Rigid (Edge r.A) P m) (w : Sweep V) (base : V) :
    Divided I r P c l (r.subdivisions w base I.f P c l m) :=
  descend_ok (R := History I r P c l) (fun _ hn _ h => h.step w base hn) (g.history e s hm)

end LDMI
