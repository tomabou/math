import Rank2.Eliminate.Multiple

/-! Elimination of a conjunction of equations with one inequation.
The sum of coefficient counts plus the number of equations is a budget
on the number of Euclidean reductions, even at specializations where
the formal leading coefficient vanishes. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate

def mass : List U → ℕ
  | [] => 0
  | e::l => e.size+1+mass l

def branch (t : Tm) (f e : Unit → Fml) : Fml :=
  if t = .zero then f () else if t = .one then e () else
    let c := Fml.eq t .zero
    .or (.and c (f ())) (.and c.not (e ()))

def combine (next : List U → Fml) (p q : U) (l : List U) : Fml :=
  if p.size = 0 then next (q::l)
  else branch p.top (fun _ => next (p.trim::q::l)) (fun _ => next (p::p.cancel q::l))

def single (next : List U → Fml) (p g : U) : Fml :=
  if p.size = 0 then next [] else branch p.top (fun _ => next [p.trim]) (fun _ => p.avoids g)

def eliminate (g : U) : ℕ → List U → Fml
  | 0, _ => .not g.identicallyZero
  | _+1, [] => .not g.identicallyZero
  | r+1, [p] => single (eliminate g r) p g
  | r+1, p::q::l =>
    if p.size ≤ q.size then combine (eliminate g r) p q l
    else combine (eliminate g r) q p l

variable {K : Type} [Field K]

def common (x : ℕ → K) (z : K) (l : List U) : Prop :=
  ∀ f ∈ l, (f.poly x).eval z = 0

def Point (x : ℕ → K) (l : List U) (g : U) : Prop :=
  ∃ z, common x z l ∧ (g.poly x).eval z ≠ 0

@[simp] theorem common_cons (x : ℕ → K) (z : K) (p : U) (l : List U) :
    common x z (p::l) ↔ (p.poly x).eval z = 0 ∧ common x z l := by
  simp [common]

@[simp] theorem common_nil (x : ℕ → K) (z : K) : common x z [] := by simp [common]

variable {x : ℕ → K} {p q g : U} {l : List U}

theorem swap : Point x (q::p::l) g ↔ Point x (p::q::l) g := by
  simp only [Point,common_cons,and_left_comm]

theorem trim_point (h : p.top.eval x = 0) :
    Point x (p.trim::l) g ↔ Point x (p::l) g := by
  simp only [Point,common_cons,U.poly_trim h]

theorem skip_point (h : p.size = 0) :
    Point x (p::l) g ↔ Point x l g := by
  simp only [Point,common_cons,U.null h,Polynomial.eval_zero,true_and]

theorem reduce_point (h : p.top.eval x ≠ 0) (hle : p.size ≤ q.size) :
    Point x (p::p.cancel q::l) g ↔ Point x (p::q::l) g := by
  simp only [Point,common_cons]
  apply exists_congr
  intro z
  by_cases hz : (p.poly x).eval z = 0
  · rw [U.on_root h hle hz]
  · simp [hz]

variable [DecidableEq K] {t : Tm} {f e : Unit → Fml} {next : List U → Fml} {r : ℕ}

theorem branch_yes (h : t.eval x = 0) :
    (branch t f e).holds x ↔ (f ()).holds x := by
  have hn : t ≠ .one := by intro he;simp [he,Tm.eval] at h
  simp only [branch,hn,↓reduceIte]
  split
  · exact Iff.rfl
  · simp [Tm.eval,h]

theorem branch_no (h : t.eval x ≠ 0) :
    (branch t f e).holds x ↔ (e ()).holds x := by
  have hn : t ≠ .zero := by intro he;exact h (he ▸ rfl)
  simp only [branch,hn,↓reduceIte]
  split
  · exact Iff.rfl
  · simp [Tm.eval,h]

def Suitable (x : ℕ → K) (g : U) (r : ℕ) (next : List U → Fml) : Prop :=
  ∀ l, mass l ≤ r → ((next l).holds x ↔ Point x l g)

theorem combine_ok (h : Suitable x g r next) (hle : p.size ≤ q.size)
    (hs : mass (p::q::l) ≤ r+1) :
    (combine next p q l).holds x ↔ Point x (p::q::l) g := by
  rw [combine]
  simp only [mass] at hs
  split
  · next he =>
    rw [skip_point he,h _ (by simp only [mass];omega)]
  · by_cases hz : p.top.eval x = 0
    · rw [branch_yes hz,h _ (by simp only [mass,U.trim];omega),trim_point hz]
    · rw [branch_no hz,h _ (by simp only [mass,U.cancel,U.capture_size];omega),reduce_point hz hle]

end Rank2.Synth.Eliminate
