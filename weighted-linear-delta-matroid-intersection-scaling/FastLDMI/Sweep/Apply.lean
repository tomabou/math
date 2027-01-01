import FastLDMI.Sweep.Meet

/-!
# Applying an ordered fan schedule

One traversal computes the pre-change rows. Two independent applications
of the charged interval product give the final matrix and the contacts
at first meetings. The latter zero out the internal part of each row.
-/

namespace FastLDMI.Sweep

open MM MM.Schur Matrix Finset TimeSplit
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}

structure Tables (K : Type) (k n : ℕ) where
  rows : Rect K k n
  last : Sq K n
  contacts : Sq K n

def base (A : Sq K n) (q : Fin k → Fin n) : Result (Rect K k n) :=
  let rows := tabulate (Bound.given k) fun i =>
    ⟨A (q i),1+1+1+1+1⟩
  ⟨Matrix.of rows.value,rows.cost⟩

omit [Field K] in
theorem base_eq (A : Sq K n) (q : Fin k → Fin n) :
    base A q = ⟨selected A q,loopCost k 5⟩ := by
  simp only [base,tabulate_uniform]; rfl

def erase (Y : Rect K k n) (Z : Zones k n) : Result (Rect K k n) :=
  let r := tabulate (Bound.given k) fun i => tabulate (Bound.given n) fun j =>
    ⟨if Z i j then 0 else Y i j,5+1+1+5⟩
  ⟨Matrix.of r.value,r.cost⟩

theorem erase_eq (Y : Rect K k n) (Z : Zones k n) :
    erase Y Z = ⟨outside Y Z,rowCost k n 12⟩ := by
  simp only [erase,tabulate_uniform]; rfl

def run (d : Bank) (H : ℕ) (S : Scheme K k n) (q : Fin k → Fin n) (Z : Zones k n)
    (A : Sq K n) : Result (Tables K k n) :=
  let e := tabulate (Bound.given n) fun i => (⟨i,1⟩ : Result (Fin n))
  let x := base A q
  let y := walk d H S q x.value
  let w := erase y.value Z
  let u := cross d H S y.value e.value
  let v := cross d H S w.value e.value
  let a := plus A u.value
  let b := plus A v.value
  ⟨⟨y.value,a.value,b.value⟩,
    1+e.cost+1+x.cost+1+y.cost+1+w.cost+1+u.cost+1+v.cost+1+a.cost+1+b.cost+3⟩

def finish (d : Bank) (H : ℕ) (S : Scheme K k n) :=
  1 + loopCost n 1 + 1 + loopCost k 5 + 1 + 1 + rowCost k n 12 +
    1 + crossCost d H S id + 1 + crossCost d H S id +
    1 + rowCost n n 11 + 1 + rowCost n n 11 + 3

theorem run_eq (g : d.Good) {S : Scheme K k n} (v : S.Good H)
    (q : Fin k → Fin n) (Z : Zones k n) (A : Sq K n) :
    run d H S q Z A =
      let y := walk d H S q (selected A q)
      ⟨⟨y.value,current A S y.value k,between A S y.value Z⟩,y.cost + finish d H S⟩ := by
  simp only [run,tabulate_uniform,base_eq,erase_eq,cross_eq g v,plus_eq,
    current_last,between,finish]
  congr 1
  unfold id
  omega

structure Correct (S : Scheme K k n) (q : Fin k → Fin n) (Z : Zones k n) (A : Sq K n)
    (T : Tables K k n) : Prop where
  serial : Serial S q (selected A q) T.rows
  last : T.last = current A S T.rows k
  contacts : T.contacts = between A S T.rows Z

namespace Correct
open LDMI

variable {S : Scheme K k n} {q : Fin k → Fin n} {Z : Zones k n}
    {A : Sq K n} {T : Tables K k n} (e : Correct S q Z A T)
include e

theorem hub (i : Fin k) (j : Fin n) :
    T.rows i j = current A S T.rows i.val (q i) j := e.serial.hub i j

theorem get (a : Local S Z) {x y : Fin n} {t} (h : Starts Z x y t) :
    T.contacts x y = current A S T.rows t x y := by rw [e.contacts,contact a h]

theorem change (a : Alt A) (f : ∀ i, S.rho i (q i) = 0) (i : Fin k) :
    current A S T.rows (i.val+1) =
      (move S q i)ᵀ * current A S T.rows i.val * move S q i :=
  e.serial.congruence a f i

theorem alt (a : Alt A) : Alt T.last := e.last.symm ▸ e.serial.alt a k le_rfl

end Correct
end
end FastLDMI.Sweep
