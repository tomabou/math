import GMP.Near.Engine.Supply

/-!
# Computing the physical setup descriptors

The request includes a cut-width bound. The chip size, threshold
and allocated owner capacity are computed from the source header.
-/

namespace GMP.Near.Engine

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Header := ℕ × ℕ × ℕ
abbrev Input (k : ℕ) (E : Type) := ℕ × Aggregate.Raw k E

variable {E D T H : Type} {k : ℕ}

def header (v : Input k E) : Header := (v.2.1.1.1,v.1,v.2.1.1.2.2.2)

def shortPlan (k : ℕ) (f : Bool) (x : Header) : Run Tiny.Params :=
  Cost.bind (Outer.bits x.1) fun w =>
  Cost.bind (Cost.div w 8) fun i =>
  Cost.bind (Cost.add i 1) fun s =>
  Cost.bind (Cost.mul (Partition.smallFactor f k) x.2.2) fun b =>
  ret (s,b,x.2.1)

def longPlan (k : ℕ) (f : Bool) (x : Header) : Run ℕ :=
  Cost.bind (Cost.mul (Partition.smallFactor f k) x.2.2) fun b =>
  Cost.add b x.2.1

theorem checkedShortPlan (k : ℕ) (f : Bool) : Checked Bit (shortPlan k f) := by
  have h : Checked Bit (fun x : Header × ℕ => keep x.1 (
      Cost.bind (Cost.div x.2 8) fun i =>
      Cost.bind (Cost.add i 1) fun s =>
      Cost.bind (Cost.mul (Partition.smallFactor f k) x.1.2.2) fun b =>
      ret (s,b,x.1.2.1))) := by
    apply letKeep
    · certify_cost
    apply letKeep
    · certify_cost
    apply letKeep
    · exact .idx .mul (.lit .index (Partition.smallFactor f k)) (by certify_cost)
    exact .value (by certify_cost)
  exact .output (.pipe (Outer.checkedBits (.fst .arg)) h) .snd

theorem checkedLongPlan (k : ℕ) (f : Bool) : Checked Bit (longPlan k f) := by
  have h : Expr Bit (longPlan k f) := by
    unfold longPlan
    exact .bind (p := fun x : Header => Cost.mul (Partition.smallFactor f k) x.2.2)
      (q := fun y : Header × ℕ => Cost.add y.2 y.1.2.1)
      (.idx .mul (.lit .index _) (.snd (.snd .arg)))
      (.idx .add (.snd .arg) (.fst (.snd (.fst .arg))))
  exact .observe h

def start (p : Machine E D T H) (code : Header → Run D) (v : Input k E) :=
  Cost.bind (code (header v)) fun d => load (p.method k) p.lists (d,v.2)

theorem checkedStart (p : Machine E D T H) (code : Header → Run D) (ok : Checked Bit code) :
    Checked Bit (start (k := k) p code) := by
  have input : Move Bit (fun v : Input k E => (v.2,header v)) := by
    unfold header
    certify_cost
  exact .pipe (.input input (.frame ok)) (.input .swap (checkedLoad (p.method k) p.lists))

end GMP.Near.Engine

namespace GMP.Near.Engine

open GMP.Cost
open GMP.Near.Bins (Snapshot)

variable {E D T H : Type} {k : ℕ}
    {p : Machine E D T H} {h : Rates} {x : Batch k} {c d J : ℕ}
    {S : Snapshot E} {e : E} {a : Ports E} {f rev : Bool} {A r : ℕ}

def Batch.input (x : Batch k) (e : E) : Input k E := (x.cuts,x.s,x.r,e)

theorem shortPlan_spec (f : Bool) (x : Batch k) (e : E) (pos : 0 < x.n) :
    let z := shortPlan k f (header (x.input e))
    z.1 = x.packedPlan f ∧ z.2+1 ≤ 32*x.n := by
  obtain ⟨eq,cost⟩ := Outer.bits_spec x.n
  have := Outer.width_le x.n
  change (shortPlan k f (x.n,x.cuts,x.s.1.2.2.2)).1 = _ ∧
    (shortPlan k f (x.n,x.cuts,x.s.1.2.2.2)).2+1 ≤ _
  simp only [shortPlan,Cost.bind,eq,Cost.div,Cost.add,Cost.mul,ret]
  exact ⟨rfl,by omega⟩

theorem longPlan_spec (f : Bool) (x : Batch k) (e : E) (pos : 0 < x.n) :
    let z := longPlan k f (header (x.input e))
    z.1 = x.longPlan f ∧ z.2+1 ≤ 32*x.n := by
  refine ⟨rfl,?_⟩
  change 3+1 ≤ _
  omega

def Launched (p : Machine E D T H) (h : Rates) (x : Batch k) (c J : ℕ)
    (S : Snapshot E) (e : E) (y : Run (Frozen (p.method k) T × E)) :=
  y.1.2 = e ∧ ∃ F : Frame E T H, Resident p h x c J F ∧ F.cold p x S Pure.zero y.1.1 e ∧
    y.2 + F.stored h y.1.1 ≤ (J+32)*x.amount

theorem launch {m : D} {code : Header → Run D}
    (u : Uniform p k h) (fits : Fits x c d)
    (plan : (code (header (x.input e))).1 = m ∧ (code (header (x.input e))).2+1 ≤ 32*x.n)
    (supply : Supplied p h x c J m) (valid : S.valid e) :
    Launched p h x c J S e (start p code (x.input e)) := by
  have cost := load_spec u fits.ready fits.axes supply valid
  have count : 32*x.n ≤ 32*x.amount :=
    Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  simp only [start,Cost.bind,plan.1,Launched]
  obtain ⟨eq,F,res,cold,time⟩ := cost
  refine ⟨eq,F,res,cold,?_⟩
  have enough := plan.2.trans count
  rw [Nat.add_mul]
  exact (show ∀ x y z a b : ℕ, x+1 ≤ b → y+z ≤ a → x+y+1+z ≤ a+b by
    intros; omega) _ _ _ _ _ enough time

end GMP.Near.Engine

namespace GMP.Near.Engine

open GMP.Near.Bins (Snapshot)

variable {E : Type} {k : ℕ}
    {h : Rates} {x : Batch k} {c d : ℕ}
    {S : Snapshot E} {e : E} {a : Ports E} {f rev : Bool} {A r : ℕ}

theorem Bounds.short (u : Bounds a f rev k c d h A r) (fits : Fits x c d)
    (tiny : x.tiny = true) (valid : S.valid e) :
    Launched (small a f rev c) h x c (x.allowance A r) S e
      (start (small a f rev c) (shortPlan k f) (x.input e)) :=
  launch u.packed fits (shortPlan_spec f x e fits.positive) (u.tiny x fits tiny) valid

theorem Bounds.long (u : Bounds a f rev k c d h A r) (fits : Fits x c d)
    (big : x.tiny = false) (valid : S.valid e) :
    Launched (large a f rev) h x c (x.allowance A r) S e
      (start (large a f rev) (longPlan k f) (x.input e)) :=
  launch u.ordinary fits (longPlan_spec f x e fits.positive) (u.geometric x fits big) valid

end GMP.Near.Engine
