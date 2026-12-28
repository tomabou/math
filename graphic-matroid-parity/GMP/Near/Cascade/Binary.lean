import GMP.Near.Cascade.Report

/-!
# Scalar binary search for a predecessor count

Search runs for a supplied number of iterations h. Correctness
requires n < 2^h, and the assumption is used only in the proof.
-/

namespace GMP.Near.Cascade.Binary

open GMP.Cluster GMP.Cost GMP.Near.Sample GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Input (E : Type) := E × ℕ × ℕ × ℕ

def split (f : ℕ → ℕ) (q : ℕ) (v : Token) : Token :=
  if v.1 < v.2 then
    let m := (v.1+v.2)/2
    if f m ≤ q then (m+1,v.2) else (v.1,m)
  else v

def bracket (f : ℕ → ℕ) (n q : ℕ) (v : Token) :=
  v.1 ≤ v.2 ∧ v.2 ≤ n ∧
    (∀ i < v.1, f i ≤ q) ∧ ∀ i < n, v.2 ≤ i → q < f i

variable {f : ℕ → ℕ} {n q p j : ℕ} {v : Token}

theorem halve (f : ℕ → ℕ) (q : ℕ) (v : Token) :
    let w := split f q v
    2*(w.2-w.1) ≤ v.2-v.1 := by
  simp only [split]
  split_ifs <;> (try dsimp only) <;> omega

theorem narrow (h : MonotoneKeys f n) (a : bracket f n q v) :
    bracket f n q (split f q v) := by
  obtain ⟨lo,hi,s,t⟩ := a
  unfold split
  split
  next active =>
    dsimp only
    have mid : (v.1+v.2)/2 < n := by omega
    split
    next yes =>
      refine ⟨by dsimp; omega,hi,?_,t⟩
      exact fun _ lt => (h (Nat.le_of_lt_succ lt) mid).trans yes
    next no =>
      refine ⟨by dsimp; omega,mid.le,s,?_⟩
      exact fun _ lt ge => (lt_of_not_ge no).trans_le (h ge lt)
  exact ⟨lo,hi,s,t⟩

def Invariant (f : ℕ → ℕ) (n q j : ℕ) (v : Token) :=
  bracket f n q v ∧ 2^j*(v.2-v.1) ≤ n

theorem start (f : ℕ → ℕ) (n q : ℕ) : Invariant f n q 0 (0,n) := by
  simp [Invariant,bracket]
  omega

theorem step (h : MonotoneKeys f n) (a : Invariant f n q j v) :
    Invariant f n q (j+1) (split f q v) := by
  refine ⟨narrow h a.1,?_⟩
  rw [pow_succ,Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (halve f q v)).trans a.2

theorem finish (a : Invariant f n q j v) (time : n < 2^j) : Prefix f n q v.1 := by
  obtain ⟨⟨lo,hi,s,t⟩,small⟩ := a
  have eq : v.1 = v.2 := by
    by_contra! ne
    have lower := Nat.mul_le_mul_left (2^j) (show 1 ≤ v.2-v.1 by omega)
    rw [Nat.mul_one] at lower
    exact time.not_ge (lower.trans small)
  exact ⟨lo.trans hi,fun i lt => ⟨s i,fun yes => lt_of_not_ge fun ge =>
    (t i lt (eq ▸ ge)).not_ge yes⟩⟩

variable {E F : Type} [Field F] [DecidableEq F] {readKey : E × ℕ → ℕ}

def update (g : E × ℕ → ℕ) (z : Input E × Token) :=
  split (fun i => g (z.1.1,i)) z.1.2.1 z.2

def updateFormula (p : Formula F readKey) : Formula F (update readKey) := by
  fixed_formula [p]

def stepRun (p : Formula F readKey) (_i : ℕ) (s : Input E) (v : Token) :=
  Cost.bind ((updateFormula p).run (s,v)) ret

def binary (p : Formula F readKey) (s : Input E) :=
  let z := loop s.2.2.2 (fun i => stepRun p i s) (0,s.2.2.1)
  (z.1.1,z.2)

theorem checkedStepRun (p : Formula F readKey) :
    Checked F (fun z : ℕ × Input E × Token => keep z.2.1 (stepRun p z.1 z.2.1 z.2.2)) := by
  unfold stepRun
  apply letKeep
  · exact .input (.snd .arg) (updateFormula p).check
  exact .value (.split (.comp .snd .fst) .arg)

theorem checkedBinary (p : Formula F readKey) :
    Checked F (fun s => keep s (binary p s)) := by
  have steps := checkedLoop (body := stepRun p) (n := fun s => s.2.2.2)
    (.snd (.snd (.snd .arg))) (checkedStepRun p)
  have init : Move F (fun s : Input E => (s,0,s.2.2.1)) :=
    .save (.pair .index .index) (.pair (.lit .index 0) (.fst (.snd (.snd .arg))))
  exact .output (.input init steps) (.split .arg .fst)

theorem binary_spec (p : Formula F readKey) :
    ∃ C : ℕ, ∀ e n q h, MonotoneKeys (fun i => readKey (e,i)) n → n < 2^h →
      let z := binary p (e,q,n,h)
      Prefix (fun i => readKey (e,i)) n q z.1 ∧ z.2 ≤ 1+C*h := by
  obtain ⟨C,bound⟩ := (updateFormula p).bounded
  refine ⟨C+3,?_⟩
  intro e n q h sorted time
  let f := fun i => readKey (e,i)
  have work (i) (_ : i < h) v (a : Invariant f n q i v) :
      Invariant f n q (i+1) (stepRun p i (e,q,n,h) v).1 ∧
      (stepRun p i (e,q,n,h) v).2 ≤ C+1 := by
    simp only [stepRun,Cost.bind,ret,(updateFormula p).value,Nat.add_zero]
    exact ⟨step sorted a,Nat.add_le_add_right (bound _) _⟩
  obtain ⟨done,cost⟩ := loop_bound (Invariant f n q) (start ..) work
  have result := finish done time
  exact ⟨result,cost.trans_eq (by rw [Nat.mul_comm])⟩

end GMP.Near.Cascade.Binary
