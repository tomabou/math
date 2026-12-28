import GMP.Near.Geo.Store

/-!
# A linear scan into a sparse index

The two limits are a count of actual items and a logical address
span. No loop runs over the logical span.
-/

namespace GMP.Near.Markers.Write

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep checkedLoop loop_bound)

abbrev Bounds := ℕ × ℕ
abbrev Job (X : Type) := X × Bounds
abbrev Item (X : Type) := (X × ℕ) × Sparse
abbrev Body (X : Type) := ℕ → Job X → Sparse → Run Sparse

variable {X : Type} {limits : X → Bounds} {f : Item X → ℕ × ℕ}


def assign (p : Formula Bit f) (v : Item X) :=
  Cost.bind (p.run v) fun c => Sparse.setAt (v.2,c)

theorem checkedAssign (p : Formula Bit f) :
    Checked Bit (fun v => keep v.1 (assign p v)) :=
  .bind p.check (.input .assoc (.frame Sparse.setAt_checked))

def step (p : Formula Bit f) : Body X := fun i z s => assign p ((z.1,i),s)

theorem checkedStep (p : Formula Bit f) :
    Checked Bit (fun v : ℕ × Job X × Sparse =>
      keep v.2.1 (step p v.1 v.2.1 v.2.2)) := by
  have pre : Move Bit (fun z : ℕ × Job X × Sparse =>
      (z.2.1.2,(z.2.1.1,z.1),z.2.2)) := by certify_cost
  have post : Move Bit (fun z : Bounds × (X × ℕ) × Sparse => ((z.2.1.1,z.1),z.2.2)) :=
    by certify_cost
  exact .output (.input pre (.frame (checkedAssign p))) post

def fill (p : Formula Bit f) (z : Job X) :=
  Cost.bind (Sparse.reserve z.2.2) fun s => Cost.loop z.2.1 (fun i => step p i z) s

theorem checkedFill (p : Formula Bit f) : Checked Bit (fun z => keep z (fill p z)) := by
  have pre : Move Bit (fun z : Job X => (z,z.2.2)) := by certify_cost
  exact .pipe (.input pre (.frame Sparse.reserve_checked))
    (checkedLoop (.fst (.snd .arg)) (checkedStep p))

def execute (g : Formula Bit limits) (p : Formula Bit f) := Fixed.pass g.run (fill p)

theorem checked (g : Formula Bit limits) (p : Formula Bit f) :
    Checked Bit (fun z => keep z (execute g p z)) :=
  checkedCompute g (checkedFill p)

def advance (f : Item X → ℕ × ℕ) (x : X) (i : ℕ) (s : Sparse) :=
  let t := f ((x,i),s)
  Geo.put s t.1 t.2

theorem equals (p : Formula Bit f) (z : Job X) (i : ℕ) (s : Sparse) :
    (step p i z s).1 = advance f z.1 i s := by
  rw [step,assign,Cost.bind_val,p.value]
  rfl

theorem fee (p : Formula Bit f) : ∃ C : ℕ, ∀ z i s, (step p i z s).2 ≤ C := by
  obtain ⟨A,u⟩ := p.bounded
  refine ⟨A+37,fun z i s => ?_⟩
  rw [step,assign,Cost.bind_cost]
  exact (Nat.add_le_add_right (Nat.add_le_add (u _) (Sparse.bound_setAt _ _ _)) 1).trans_eq
    (by omega)

end GMP.Near.Markers.Write

/-! # Loop invariant and price of the location scan -/

namespace GMP.Near.Markers.Write

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep checkedLoop loop_bound)

variable {X : Type} {limits : X → Bounds} {f : Item X → ℕ × ℕ}


theorem spec (g : Formula Bit limits) (p : Formula Bit f) :
    ∃ C : ℕ, ∀ (x : X) (P : ℕ → Sparse → Prop),
      P 0 (Geo.blank (limits x).2) →
      (∀ i < (limits x).1, ∀ s, P i s → P (i+1) (advance f x i s)) →
      let z := execute g p x
      P (limits x).1 z.1 ∧ z.2 ≤ C*((limits x).1+1) := by
  obtain ⟨A,body⟩ := fee p
  obtain ⟨B,start⟩ := g.bounded
  refine ⟨A+B+9,?_⟩
  intro x P b h
  have s : ∀ i < (limits x).1, ∀ y, P i y →
      P (i+1) (step p i (x,limits x) y).1 ∧ (step p i (x,limits x) y).2 ≤ A := by
    intro i hi y t
    exact ⟨by rw [equals]; exact h i hi y t,body _ _ _⟩
  obtain ⟨endOK,time⟩ := loop_bound P b s
  simp only [execute,Fixed.pass,fill,Cost.bind,g.value]
  refine ⟨endOK,?_⟩
  have setup : (Sparse.reserve (limits x).2).2 = 6 := rfl
  have := start x
  change _ + ( _ + (Cost.loop _ _ (Geo.blank _)).2 + 1) + 1 ≤ _
  have := Nat.mul_le_mul_left (limits x).1 (show A+2 ≤ A+B+9 by omega)
  rw [Nat.mul_succ (A+B+9),Nat.mul_comm (A+B+9)]
  omega

@[simp] theorem advance_size (f : Item X → ℕ × ℕ) (x : X) (i : ℕ) (s : Sparse) :
    (advance f x i s).size = s.size := Geo.put_size _ _ _

theorem read_other {x : X} {i j : ℕ} {s : Sparse} (ne : (f ((x,i),s)).1 ≠ j) :
    Geo.read (advance f x i s,j) = Geo.read (s,j) :=
  Geo.outside ne _

theorem read_at {x : X} {i : ℕ} {s : Sparse} (lt : (f ((x,i),s)).1 < s.size) :
    Geo.read (advance f x i s,(f ((x,i),s)).1) = (f ((x,i),s)).2 :=
  Geo.put_at lt _

end GMP.Near.Markers.Write

/-!
# Largest selected step of each owner on each day

A word contains the one-based position of a winner. Its step is
read through the same metadata, so one scalar index suffices.
-/

namespace GMP.Near.Markers.Maximum

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

variable {X : Type} {f : X × ℕ → ℕ × ℕ} {g : X → Write.Bounds} {x : X}
  {j k n p : ℕ} {s : Sparse}


def key (f : X × ℕ → ℕ × ℕ) (x : X) (i : ℕ) := (f (x,i)).1
def score (f : X × ℕ → ℕ × ℕ) (x : X) (i : ℕ) := (f (x,i)).2

def Winner (f : X × ℕ → ℕ × ℕ) (x : X) (n j p : ℕ) :=
  (p = 0 ∧ ∀ i < n, key f x i ≠ j) ∨
    ∃ w < n, p = w+1 ∧ key f x w = j ∧
      ∀ i < n, key f x i = j → score f x i ≤ score f x w

theorem Winner.skip (h : Winner f x n j p) (ne : key f x n ≠ j) :
    Winner f x (n+1) j p := by
  rcases h with ⟨z,none⟩|⟨i,hi,rfl,eq,top⟩
  · refine .inl ⟨z,fun i hi => ?_⟩
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | lt
    · exact ne
    exact none i lt
  refine .inr ⟨i,hi.trans (Nat.lt_succ_self _),rfl,eq,fun l hl matchKey => ?_⟩
  have : l ≠ n := by rintro rfl; exact ne matchKey
  exact top l (by omega) matchKey

def better (f : X × ℕ → ℕ × ℕ) (x : X) (i p : ℕ) :=
  if p = 0 then i+1 else if score f x (p-1) < score f x i then i+1 else p

theorem Winner.add (h : Winner f x n (key f x n) p) :
    Winner f x (n+1) (key f x n) (better f x n p) := by
  right
  rcases h with ⟨rfl,zero⟩|⟨w,hw,rfl,e,top⟩
  · refine ⟨n,Nat.lt_succ_self _,rfl,rfl,fun l hl eq => ?_⟩
    rcases Nat.lt_succ_iff.mp hl |>.eq_or_lt with rfl | lt
    · exact le_rfl
    exact (zero _ lt eq).elim
  simp only [better,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
  split
  next improves =>
    refine ⟨n,Nat.lt_succ_self _,rfl,rfl,fun l hl eq => ?_⟩
    rcases Nat.lt_succ_iff.mp hl |>.eq_or_lt with rfl | lt
    · exact le_rfl
    exact (top _ lt eq).trans improves.le
  next stays =>
    refine ⟨w,hw.trans (Nat.lt_succ_self _),rfl,e,fun l hl eq => ?_⟩
    rcases Nat.lt_succ_iff.mp hl |>.eq_or_lt with rfl | lt
    · exact Nat.le_of_not_gt stays
    exact top _ lt eq

end GMP.Near.Markers.Maximum

/-! # One scalar pass builds all maxima -/

namespace GMP.Near.Markers.Maximum

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

variable {X : Type} {f : X × ℕ → ℕ × ℕ} {g : X → Write.Bounds} {x : X}
  {j k n p : ℕ} {s : Sparse}


def update (f : X × ℕ → ℕ × ℕ) (z : Write.Item X) :=
  let c := f z.1
  let p := Geo.read (z.2,c.1)
  let i := p-1
  let b := f (z.1.1,i)
  (c.1,if p=0 then z.1.2+1 else if b.2<c.2 then z.1.2+1 else p)

def updateCode (p : Formula Bit f) : Formula Bit (update f) := by
  fixed_formula [p,Geo.readFormula]

structure State (f : X × ℕ → ℕ × ℕ) (x : X) (room n : ℕ) (s : Sparse) : Prop where
  size : s.size = room
  table : ∀ j < room, Winner f x n j (Geo.read (s,j))

theorem State.next (h : State f x k n s) :
    State f x k (n+1) (Write.advance (update f) x n s) := by
  refine ⟨(Write.advance_size _ _ _ _).trans h.size,fun j hj => ?_⟩
  by_cases eq : key f x n = j
  · subst j
    have v : (update f ((x,n),s)).1 < s.size := hj.trans_eq h.size.symm
    change Winner f x (n+1) (key f x n)
      (Geo.read (Write.advance (update f) x n s,(update f ((x,n),s)).1))
    rw [Write.read_at v]
    exact (h.table _ hj).add
  rw [Write.read_other (show (update f ((x,n),s)).1 ≠ j from eq)]
  exact (h.table j hj).skip eq

def build (a : Formula Bit g) (b : Formula Bit f) := Write.execute a (updateCode b)

theorem checked (a : Formula Bit g) (b : Formula Bit f) :
    Checked Bit (fun x => Reduction.ArrayCode.keep x (build a b x)) :=
  Write.checked a (updateCode b)

theorem spec (a : Formula Bit g) (b : Formula Bit f) : ∃ C : ℕ, ∀ x,
    State f x (g x).2 (g x).1 (build a b x).1 ∧ (build a b x).2 ≤ C*((g x).1+1) := by
  obtain ⟨C,v⟩ := Write.spec a (updateCode b)
  refine ⟨C,fun x => v x (State f x (g x).2) ?_ (fun _ _ _ h => h.next)⟩
  exact ⟨rfl,fun _ _ => .inl ⟨rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩⟩

theorem State.select (h : State f x k n s) (hj : j < k) {i : ℕ} (hi : i < n)
    (atKey : key f x i = j) :
    ∃ w < n, Geo.read (s,j) = w+1 ∧ key f x w = j ∧ score f x i ≤ score f x w := by
  rcases h.table j hj with ⟨_,v⟩|⟨w,hw,r,a,t⟩
  · exact (v i hi atKey).elim
  exact ⟨w,hw,r,a,t i hi atKey⟩

end GMP.Near.Markers.Maximum
