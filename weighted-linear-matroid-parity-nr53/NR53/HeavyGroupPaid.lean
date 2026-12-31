import NR53.HeavyGroupExact

/-! Precompute all mask sizes from entry indices. Cache every prefix of the reference decisions by one scan. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Heavy.Group
open Finset Nested
variable {n m i j k l t : ℕ} {X : Grid Bool} {s : State}
  {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}

def update (m a : ℕ) (u : Mem ℕ) (k : ℕ) (p : ℕ) :=
  if k < a then p else
    switch m k (decide (u (k+1) < 2*u k)) false p

def cache (m a : ℕ) (u : Mem ℕ) :=
  scan (fun _ => m) fun k v => store v (k+1) (update m a u k (v k))

def Block.chart (x : Block) := cache x.count x.lo x.hist x.count

theorem cached (x : Block) (v : k ≤ n) : cache x.count x.lo x.hist n k =
    ribbon x.count x.lo x.standard k := by
  induction n generalizing k with
  | zero => have : k = 0 := by omega
            subst k; rfl
  | succ n ih =>
    let s := cache x.count x.lo x.hist n
    change store s (n+1) (update x.count x.lo x.hist n (s n)) k = _
    by_cases p : k = n+1
    · rw [p,store_same,show s n = _ from ih (by exact le_rfl : n ≤ n)]
      rfl
    rw [store_other _ _ p]
    exact ih (by omega)

def Block.entry (x : Block) (g : Mem ℕ) (i : ℕ) :=
  let e := x.first i
  if e < x.hi then
    switch x.count e (x.standard e) (x.individual g i) (x.chart e)
  else x.chart x.hi

theorem entry_eq (x : Block) (c : x.hi ≤ x.count) (g : Mem ℕ) (i : ℕ) :
    x.entry g i = x.stamp g x.hi i := by
  dsimp only [Block.entry,Block.stamp,key,Block.chart]
  split
  next h => rw [cached x (h.le.trans c)]
  rw [cached x c]

abbrev Traces := (ℕ × ℕ) × Mem ℕ

theorem paid_chart (a : ι → Traces) (b : Budget T) (v : ∀ i, ((a i).1.1:ℝ) ≤ T i) :
    Paid F a (fun i => cache (a i).1.1 (a i).1.2 (a i).2 (a i).1.1) T := by
  have u := Fixed.var (F:=F) (X:=Traces)
  have s := Fixed.var (F:=F) (X:=(Traces × ℕ) × Mem ℕ)
  have x := s.fst.fst
  have k := s.fst.snd
  have p := s.snd.get k
  have r := k.inc (.num 1)
  have c := (x.snd.get r).lt ((Fixed.num 2).times (x.snd.get k))
  have e := Fixed.by_test (k.lt x.fst.snd) p (c.branch (x.fst.fst.dec r) p)
  exact u.fst.fst.payScan u.fst.fst.empty (s.snd.put r e) a b v

/-! Read the final group size and the sort key for one axis from its entry time and two small caches. -/
abbrev Data := Block × Values × Mem ℕ × Mem ℕ
abbrev Task := Block × Values

def extend (z : Task) : Data := (z.1,z.2,z.1.hist,z.1.chart)

def getKey (z : Data) (i : ℕ) :=
  let x := z.1
  let e := x.first i
  let d := z.2.2.1
  let b := z.2.2.2
  if e < x.hi then
    switch x.count e (decide (d (e+1) < 2*d e))
      (decide (d (e+1) < 2*z.2.1.1 i)) (b e)
  else b x.hi

def getSize (z : Data) (i : ℕ) :=
  if z.1.first i < z.1.hi then z.2.2.1 z.1.hi else z.2.1.1 i

theorem fixed_first (F : Type) [Field F] [DecidableEq F] :
    Fixed F (fun v : Data × ℕ => v.1.1.first v.2) := by
  have a := Fixed.var (F:=F) (X:=Data × ℕ)
  have t := a.fst.fst.snd.fst.fst
  have i := a.fst.fst.snd.snd.get a.snd
  apply (Fixed.by_test (t.lt i) i t).congr
  intro x
  unfold Block.first Block.lo Block.enter
  split
  · exact (max_eq_right (by omega)).symm
  exact (max_eq_left (by omega)).symm

theorem fixed_key (F : Type) [Field F] [DecidableEq F] :
    Fixed F (fun v : Data × ℕ => getKey v.1 v.2) := by
  have a := Fixed.var (F:=F) (X:=Data × ℕ)
  have e := fixed_first F
  have b := a.fst.snd.snd.snd
  have d := a.fst.snd.snd.fst
  have t := a.fst.fst.snd.fst.snd
  have m := a.fst.fst.fst.snd
  have g := e.inc (.num 1)
  have y := (d.get g).lt ((Fixed.num 2).times (a.fst.snd.fst.fst.get a.snd))
  have u := (d.get g).lt ((Fixed.num 2).times (d.get e))
  exact Fixed.by_test (e.lt t)
    (y.branch (u.branch (b.get e) (m.inc g)) (u.branch (m.dec g) (b.get e))) (b.get t)

theorem fixed_size (F : Type) [Field F] [DecidableEq F] :
    Fixed F (fun v : Data × ℕ => getSize v.1 v.2) := by
  have a := Fixed.var (F:=F) (X:=Data × ℕ)
  have t := a.fst.fst.snd.fst.snd
  exact Fixed.by_test ((fixed_first F).lt t)
    (a.fst.snd.snd.fst.get t) (a.fst.snd.fst.fst.get a.snd)

/-! Execute an entire group by elementary operations in linear time in width plus number of records. -/
theorem paid_extend (a : ι → Task) (b : Budget T) (u : ∀ i, ((a i).1.width:ℝ) ≤ T i)
    (w : ∀ i, (((a i).1.count+2:ℕ):ℝ) ≤ T i) :
    Paid F a (fun i => extend (a i)) T := by
  have s := Paid.input (F:=F) (a:=a) (T:=T)
  have r := s.fst.seq (paid_hist _ b u w)
  have v := ((s.fst.fst.snd.pair s.fst.snd.fst.fst).pair r).seq
    (paid_chart _ b (fun i => (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (w i)))
  exact s.fst.pair (s.snd.pair (r.pair v))

theorem paid_move (a : ι → Task) (b : Budget T) (u : ∀ i, ((a i).1.width:ℝ) ≤ T i)
    (w : ∀ i, (((a i).1.count+2:ℕ):ℝ) ≤ T i)
    (w' : ∀ i, ((2*(a i).1.count+1:ℕ):ℝ) ≤ T i)
    (c : ∀ i, (a i).1.hi ≤ (a i).1.count) :
    Paid F a (fun i => (a i).1.move (a i).2) T := by
  have e := paid_extend (F:=F) a b u w
  have p := Fixed.var (F:=F) (X:=Data)
  have r := e.seq (p.fst.fst.fst.payTab (.num 0) (fixed_size F) _ b u)
  have t := e.seq (p.fst.fst.fst.payTab (.num 0) (fixed_key F) _ b u)
  have g : Paid F a (fun i => (a i).1.codes (a i).2) T := by
    apply t.congr
    intro i
    exact congrArg (tab 0 (a i).1.width) (funext (fun j => entry_eq _ (c i) _ j))
  have x := Fixed.var (F:=F) (X:=Task)
  have h := (x.fst.fst.fst.pair ((Fixed.num 2).times x.fst.fst.snd)).paid a b
  exact r.pair ((h.pair (Paid.input.snd.snd.pair g)).seq (paid_weave _ b u w'))

def cost (x : Block) := (x.width:ℝ) + 2*x.count + 2

theorem paid_block (a : ι → Task) (c : ∀ i, (a i).1.hi ≤ (a i).1.count) :
    Paid F a (fun i => (a i).1.move (a i).2) (fun i => cost (a i).1) := by
  apply paid_move _ _ _ _ _ c <;> intro i <;> unfold cost <;> push_cast <;>
    linarith [Nat.cast_nonneg (α:=ℝ) (a i).1.width,Nat.cast_nonneg (α:=ℝ) (a i).1.count]

end NR53.Heavy.Group
