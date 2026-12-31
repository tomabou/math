import Rank2.Forest.GridLaw

/-! Forming the initial feedback from a known maximum-rank point.
The inverse used is the inverse of a selected minor, extended by zero. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Pencil Transfer Internal Large Large.Scheme Run Code Primal

variable {K : Type} [Field K] [DecidableEq K] {m n p N w H G b : ℕ}
    {x : Fin m → K} {g : Gauge K} {a : Data n p m K}

def tools (q : Scheme N w H G) (n p m : ℕ) : Tools n p m :=
  ⟨q.mm,q.mm,q.solve⟩

theorem ready (q : Scheme N w H G) (hi : Fintype.card (Fin n) ≤ N)
    (hj : Fintype.card (Fin p) ≤ N) (hk : Fintype.card (Line m) ≤ N) :
    Ready (tools q n p m) N w w H G :=
  ⟨q.pos,hi,hj,hk,q.product hi hk hk,q.product hi hj hk,q.elim hi hj⟩

abbrev Filled (n p m : ℕ) := Both (Big n p m) (Rect n p)

def seed (q : Scheme N w H G) (n p m : ℕ) :
    Code (Filled n p m) (Mat (Line m) (Line m)) :=
  let a := (ident (Line m) : Code (Filled n p m) _)
  Scheme.minus (Scheme.minus a a) (q.times (q.times (.seq .fst (.seq .snd .snd)) (q.pinv .snd))
    (.seq .fst (.seq .snd .fst)))

theorem seed_ok (q : Scheme N w H G) (hi : Fintype.card (Fin n) ≤ N)
    (hj : Fintype.card (Fin p) ≤ N) (hk : Fintype.card (Line m) ≤ N)
    (ha : InputBound g b a) {A : Matrix (Fin n) (Fin p) K} (hA : Small g b A) :
    ∃ r P, q.Done g b ((Pencil.base a,u a,v a),A) (seed q n p m)
      (feedback P (u a) (v a)) 7 ∧ Elim.Pivot A r P := by
  let x : Filled n p m K := ((Pencil.base a,u a,v a),A)
  have he : q.Done g b x .snd A 0 := Done.start _ ⟨rfl,le_rfl,le_rfl⟩ hA
  have hu : q.Done g b x (.seq .fst (.seq .snd .fst)) (u a) 0 :=
    Done.start _ ⟨rfl,le_rfl,le_rfl⟩ ha.2.1
  have hv : q.Done g b x (.seq .fst (.seq .snd .snd)) (v a) 0 :=
    Done.start _ ⟨rfl,le_rfl,le_rfl⟩ ha.2.2
  obtain ⟨r,P,hp,hr⟩ := he.pivot hi hj
  have hh := ident_ok (W₀ := Filled n p m) q g b x hk
  have hf := (hh.sub hh hk hk).sub ((hv.mul hp hk hj hi).mul hu hk hi hk) hk hk
  rw [sub_self,zero_sub] at hf
  exact ⟨r,P,hf,hr⟩

def initial (q : Scheme N w H G) (n p m : ℕ) :
    Code (Primal.Task n p m) (Mat (Line m) (Line m)) :=
  (.pair (.seq .fst stack) (form (tools q n p m)) : Code (Primal.Task n p m) _).seq
    (seed q n p m)

def initialH (N H G b : ℕ) := roof N H G (formH N H b) 7

theorem initial_ok (q : Scheme N w H G) (hi : Fintype.card (Fin n) ≤ N)
    (hj : Fintype.card (Fin p) ≤ N) (hk : Fintype.card (Line m) ≤ N)
    (ha : InputBound g b a) (hx : Stage.Bounded g b x) (s : Support m) :
    ∃ r P, Reads g (initial q n p m) (a,s,x) (feedback P (u a) (v a)) (19*w)
      (initialH N H G b) ∧ Small g (initialH N H G b) (feedback P (u a) (v a)) ∧
      Elim.Pivot (atPoint a (Support.all m) x) r P := by
  have hA := form_ok ha hx (ready q hi hj hk) s
  have hs := stack_meets g a q.pos (by simpa using hi) (by simpa using hj) (by simpa using hk)
  have he : Meets ((.fst : Code (Primal.Task n p m) _).run (height g) (a,s,x)) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hb : b ≤ formH N H b := by unfold formH;omega
  have ha' : InputBound g (formH N H b) a :=
    ⟨ha.1.mono hb,ha.2.1.mono hb,ha.2.2.mono hb⟩
  obtain ⟨r,P,hp,hr⟩ := seed_ok q hi hj hk ha' hA.low
  have hh : formH N H b ≤ initialH N H G b :=
    roof_mono _ _ _ _ (show 0 ≤ 7 by decide)
  refine ⟨r,P,(seq_meets (pair_meets (seq_meets he hs) hA.run) hp.expr.1).weaken ?_ ?_,
    hp.expr.2,hr⟩
  · have := q.area; omega
  · unfold initialH at *;omega

end Rank2.Triple
