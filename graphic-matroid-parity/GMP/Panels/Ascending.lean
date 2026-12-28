import GMP.Panels.Corridor

/-!
# Correctness and cost of the entire upward pass
-/

namespace GMP.Panels.Commit

open GMP.Cost

variable {R S : Type} {n h i len : ℕ} {E : Staged S} {F : Funds S}
  {V : Board (Fin n)} {B : Board R} {N : Names n R} {b : Book} {order : Order n}
  {p t : Positions (Fin n)} {s : S} {a : Stack.Buffer}

/-- The only interval lengths charged are those of the original route. -/
def cost (F : Funds S) (b : Book) (p : Positions (Fin n)) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | len+1, i => pairCost F (i+(len+1)) b (p (i+1)) + 16 + cost F b p len (i+1)

structure Ascended (F : Funds S) (N : Names n R) (B : Board R) (h : ℕ) (b : Book)
    (order : Order n) (p : Positions (Fin n)) (s : S) (k : ℕ) (z : Run (Circuit S)) : Prop where
  same : z.1.1.1 = h ∧ z.1.2.1 = b
  charge : Charge F s z.1.2.2 z.2 k
  final : ∃ u, Corridor N B h b order p h u ∧ Holds z.1.1.2 u h

def climb (E : Staged S) (len i h : ℕ) (a : Stack.Buffer) (b : Book) (s : S) :=
  loopFrom (fun j z => layer E (j,z)) len i ((h,a),b,s)

theorem ascend_step (E : Staged S) {a : Stack.Buffer} {l p r : Pair ℕ}
    (h len i : ℕ) (b : Book) (s : S)
    (left : a[i]? = some l) (now : a[i+1]? = some p)
    (right : a[higher h (i+1)]? = some r) :
    let z := choose E ((b,s),h,i+1,l,p,r)
    let t := climb E len (i+1) h (a.setIfInBounds (i+1) z.1.2) z.1.1.1 z.1.1.2
    climb E (len+1) i h a b s = (t.1,z.2+overhead h (i+1)+2+t.2) := by
  simp only [climb,loopFrom,layer_eq E b s left now right,Prod.mk.eta]

theorem ReadsPath.climb (reads : ReadsPath E F N B h b order p)
    (bound : i + len = h) (valid : F.valid s)
    (stored : Holds a t h) (c : Corridor N B h b order p i t) :
    Ascended F N B h b order p s (cost F b p len i) (Commit.climb E len i h a b s) := by
  induction len generalizing i t s a with
  | zero =>
    rw [Nat.add_zero] at bound
    subst i
    exact ⟨⟨rfl,rfl⟩,⟨valid,by change 1 + F.credit s ≤ F.credit s + 1; omega⟩,
      t,c,stored⟩
  | succ len ih =>
    have below : i < h := by omega
    have left := stored i below.le
    have now := stored (i+1) below
    have right := stored (higher h (i+1)) (upper_le below)
    rw [c.above _ (Nat.lt_succ_self i)] at now
    rw [c.above _ (Nat.lt_of_succ_le (upper_ge h (i+1)))] at right
    have joint := c.joint below
    obtain ⟨same,pay,q,storedPair,partner,localMinor⟩ :=
      (reads i below _ joint).choose valid joint
    have next := ih (i := i+1) (by omega) pay.valid (stored.set _ below q)
      (c.next partner localMinor)
    rw [ascend_step E h len i b s left now right]
    simp only [same,storedPair]
    refine ⟨next.same,?_,next.final⟩
    apply (pay.combine next.charge).pad
    dsimp only
    rw [cost,show i+(len+1) = h by omega]
    simp only [Nat.succ_eq_add_one]
    have le := overhead_le h (i+1)
    omega

theorem ReadsPath.realize {q : V.Path h} (reads : ReadsPath E F N B h b order q.pair)
    (k : Board.Restriction V B N.unit)
    (origins : ∀ x, V.level x = 0 → V.source x = true → N.actual x = N.unit x)
    (valid : F.valid s) (record : Stack.Stored a (q.trace (h+1))) :
    Ascended F N B h b order q.pair s (cost F b q.pair h 0) (Commit.realize E ((h,a),b,s)) :=
  reads.climb (Nat.zero_add h) valid (stored_iff.mp record) (Corridor.start q k origins)

end GMP.Panels.Commit
