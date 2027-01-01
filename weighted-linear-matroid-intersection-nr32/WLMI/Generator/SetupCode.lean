import WLMI.Generator.SetupStart

/-! # Index arithmetic, conditionals, and exponentiation by counted multiplication -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

namespace Ix

theorem const (n : ℕ) : Ix C (fun _ => n) := ⟨Makes.num n,Bits.const n⟩

theorem scale : Ix C C.S := ⟨(Makes.input C).fst,Short.scale.bits⟩

theorem change (h : Ix C f) (e : ∀ i, f i = g i) : Ix C g := funext e ▸ h

theorem add (a : Ix C f) (b : Ix C g) : Ix C (fun i => f i+g i) :=
  ⟨a.run.add b.run,a.bits.add b.bits⟩

theorem succ (a : Ix C f) : Ix C (fun i => (f i).succ) := a.add (const 1)

theorem sub (a : Ix C f) (b : Ix C g) : Ix C (fun i => f i-g i) :=
  ⟨a.run.sub b.run,a.bits.down (fun _ => Nat.sub_le ..)⟩

theorem mul (a : Ix C f) (b : Ix C g) : Ix C (fun i => f i*g i) :=
  ⟨a.run.mul b.run b.bits,a.bits.mul b.bits⟩

theorem div (a : Ix C f) (b : Ix C g) : Ix C (fun i => f i/g i) :=
  ⟨(a.run.pair b.run).prim .div,a.bits.down (fun _ => Nat.div_le_self ..)⟩

theorem mod (a : Ix C f) (b : Ix C g) : Ix C (fun i => f i%g i) :=
  ⟨(a.run.pair b.run).prim .mod,a.bits.down (fun _ => Nat.mod_le ..)⟩

theorem eq (a : Ix C f) (b : Ix C g) : Test C (fun i => f i = g i) := a.run.eq b.run
theorem le (a : Ix C f) (b : Ix C g) : Test C (fun i => f i ≤ g i) := a.run.le b.run
theorem lt (a : Ix C f) (b : Ix C g) : Test C (fun i => f i < g i) := a.succ.le b

theorem cond {p : C → Prop} [DecidablePred p] (h : Test C p) (a : Ix C f) (b : Ix C g) :
    Ix C (fun i => if p i then f i else g i) := by
  refine ⟨Makes.cond h a.run b.run,(a.bits.add b.bits).down fun i => ?_⟩
  split <;> omega

theorem min (a : Ix C f) (b : Ix C g) : Ix C (fun i => Min.min (f i) (g i)) :=
  (cond (a.le b) a b).change fun _ => (min_def ..).symm

theorem max (a : Ix C f) (b : Ix C g) : Ix C (fun i => Max.max (f i) (g i)) :=
  (cond (a.le b) b a).change fun _ => (max_def ..).symm

theorem pow (a : Ix C f) (b : Ix C g) (hs : Short C g) :
    Ix C (fun i => f i^g i) := by
  refine ⟨Makes.iterate (Y:=.num) (v:=fun i k => f i^k) b.run hs ?_ ?_,a.bits.pow hs⟩
  · exact (Makes.num 1).change fun _ => (pow_zero _).symm
  · intro D j p k _ _ _ u
    exact (u.mul (a.pull p).run (a.pull p).bits).change fun _ => (pow_succ ..).symm

theorem power (a : Ix C f) (k : ℕ) : Ix C (fun i => f i^k) :=
  a.pow (const k) (Short.const k)

end Ix

namespace Test
variable {p q : C → Prop} [DecidablePred p] [DecidablePred q]

theorem congr (a : Test C p) (h : ∀ i, p i ↔ q i) : Test C q :=
  a.change fun i => decide_eq_decide.mpr (h i)

theorem neg (a : Test C p) : Test C (fun i => ¬p i) :=
  (Makes.cond a (Makes.bit false) (Makes.bit true)).change fun i => by
    by_cases e : p i <;> simp [e]

theorem and (a : Test C p) (b : Test C q) : Test C (fun i => p i ∧ q i) :=
  (Makes.cond a b (Makes.bit false)).change fun i => by
    by_cases e : p i <;> simp [e]

theorem or (a : Test C p) (b : Test C q) : Test C (fun i => p i ∨ q i) :=
  (Makes.cond a (Makes.bit true) b).change fun i => by
    by_cases e : p i <;> simp [e]

end Test

end WLMI.Setup
end

/-! # A bounded search lemma and the rounded-up logarithm -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

/-- The counter remembers the smaller of the unknown target and the
number of trials so far. Only the decision routine reads the input. -/
theorem Ix.short_search (b : Short C f)
    (q : ∀ {D : Zone} {j : D → C}, Pull C D j →
      ∀ {u : D → ℕ}, Ix D u → Short D u → Test D (fun i => f (j i) ≤ u i)) :
    Ix C f := by
  obtain ⟨k,hk⟩ := b
  have lim := (Ix.scale (C:=C)).power k
  refine ⟨?_,(Short.scale.pow k).bits.down hk⟩
  have e : Makes C .num (fun i => Min.min (f i) (C.S i^k)) := by
    apply Makes.iterate (Y:=.num) (v:=fun i n => Min.min (f i) n) lim.run (Short.scale.pow k)
    · exact (Makes.num 0).change (by simp)
    intro D j p u hu hs _ h
    have t := q p hu hs
    apply (Makes.cond t h hu.succ.run).change
    intro i
    change (if f (j i) ≤ u i then Min.min (f (j i)) (u i) else (u i).succ : ℕ) = Min.min (f (j i)) (u i+1)
    split <;> omega
  exact e.change fun i => min_eq_left (hk i)

theorem Bits.clog (h : Bits C f) (g : C → ℕ) :
    Short C (fun i => Nat.clog (g i) (f i)) := by
  obtain ⟨v,e,h⟩ := h
  refine e.down fun i => ?_
  by_cases b : 1 < g i
  · exact Nat.clog_le_of_le_pow ((h i).trans (Nat.pow_le_pow_left b _))
  · rw [Nat.clog_of_left_le_one (not_lt.mp b)]
    omega

theorem Ix.clog (a : Ix C f) (b : Ix C g) :
    Ix C (fun i => Nat.clog (f i) (g i)) := by
  apply short_search (b.bits.clog f)
  intro D j p u hu hs
  have e := a.pull p
  refine (Test.or (e.le (const 1)) ((b.pull p).le (e.pow hu hs))).congr ?_
  intro i
  by_cases h : 1 < f (j i)
  · simp [not_le.mpr h,Nat.clog_le_iff_le_pow h]
  · simp [not_lt.mp h,Nat.clog_of_left_le_one (not_lt.mp h)]

end WLMI.Setup
end

/-! # Building an index from its most significant bit downwards -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

private theorem next_bin (m a b : ℕ) (e : b < a) :
    let v := (m / 2^(a-b))*2
    (if (v+1)*2^(a-(b+1)) ≤ m then v+1 else v) = m/2^(a-(b+1)) := by
  have h : m/2^(a-b) = m/2^(a-(b+1))/2 := by
    rw [Nat.div_div_eq_div_mul,←pow_succ,show a-(b+1)+1 = a-b by omega]
  dsimp only
  rw [h]
  split
  · rename_i q
    rw [←Nat.le_div_iff_mul_le (by positivity : 0 < 2^(a-(b+1)))] at q
    omega
  · rename_i q
    rw [←Nat.le_div_iff_mul_le (by positivity : 0 < 2^(a-(b+1)))] at q
    omega

theorem Ix.binary_search (hf : Bits C f)
    (q : ∀ {D : Zone} {j : D → C}, Pull C D j →
      ∀ {u : D → ℕ}, Ix D u → Test D (fun i => u i ≤ f (j i))) : Ix C f := by
  obtain ⟨g,hg,eg⟩ := hf
  obtain ⟨k,hk⟩ := hg
  let n : C → ℕ := fun i => C.S i^k+1
  have h : Ix C n := (Ix.scale.power k).succ
  have s : Short C n := (Short.scale.pow k).add (Short.const 1)
  have b : Bits C f := ⟨_,⟨k,hk⟩,eg⟩
  have z (i : C) : f i < 2^n i := (eg i).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (hk i)))
  let w (i : C) (r : ℕ) := f i/2^(n i-r)
  suffices Makes C .num (fun i => w i (n i)) from ⟨this.change (by simp [w]),b⟩
  apply Makes.iterate (Y:=.num) (v:=w) h.run s
  · exact (Makes.num 0).change fun i => by simp [w,Nat.div_eq_of_lt (z i)]
  intro D j p r hr _ he hw
  have u : Ix D (fun i => w (j i) (r i)) :=
    ⟨hw,(b.pull p).down (fun _ => Nat.div_le_self ..)⟩
  have v := u.mul (const 2)
  have size := (h.pull p).sub hr.succ
  have power := (Ix.const 2).pow size ((s.pull p).down (fun _ => Nat.sub_le ..))
  exact (Ix.cond (q p (v.succ.mul power)) v.succ v).run.change fun i =>
    next_bin (f (j i)) _ _ (he i)

theorem Ix.sqrt (h : Ix C f) : Ix C (fun i => Nat.sqrt (f i)) := by
  apply binary_search (h.bits.down (fun _ => Nat.sqrt_le_self _))
  intro D j p u a
  exact ((a.mul a).le (h.pull p)).congr fun _ => Nat.le_sqrt.symm

end WLMI.Setup
end

/-! # Building the syntax tree and the source of fair coins -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

namespace Emits
variable {p q r : C → Twin.Tree}

theorem leaf (op : Instruction) : Emits C (fun _ => Tree.atom op) :=
  ⟨.atom (.leaf op),fun _ => rfl,Allows.const 4,Under.atom (Bits.const (WeightBits.opPeak op))⟩

theorem unary (op : Unary) (h : Ix C f) : Emits C (fun i => Tree.atom (op.make (f i))) :=
  h.run.prim (.unary op)

theorem binary (op : Binary) (h : Ix C f) (g' : Ix C g) :
    Emits C (fun i => Tree.atom (op.make (f i) (g i))) :=
  (h.run.pair g'.run).prim (.binary op)

theorem read (a : Ix C f) : Emits C (fun i => Tree.atom (.read (f i))) := unary .read a
theorem colors (a : Ix C f) : Emits C (fun i => Tree.atom (.colors (f i))) := unary .colors a
theorem entries (a : Ix C f) : Emits C (fun i => Tree.atom (.entries (f i))) := unary .entries a
theorem len (a : Ix C f) : Emits C (fun i => Tree.atom (.len (f i))) := unary .len a
theorem feq (a : Ix C f) : Emits C (fun i => Tree.atom (.feq (f i))) := unary .feq a
theorem fle (a : Ix C f) : Emits C (fun i => Tree.atom (.fle (f i))) := unary .fle a
theorem val (a : Ix C f) : Emits C (fun i => Tree.atom (.val (f i))) := unary .val a
theorem inside (a : Ix C f) : Emits C (fun i => Tree.atom (.inside (f i))) := unary .inside a
theorem index (a : Ix C f) (b : Ix C g) :
    Emits C (fun i => Tree.atom (.index (f i) (g i))) := binary .index a b
theorem front (a : Ix C f) (b : Ix C g) :
    Emits C (fun i => Tree.atom (.front (f i) (g i))) := binary .front a b
theorem back (a : Ix C f) (b : Ix C g) :
    Emits C (fun i => Tree.atom (.back (f i) (g i))) := binary .back a b
theorem separate (a : Ix C f) (b : Ix C g) :
    Emits C (fun i => Tree.atom (.separate (f i) (g i))) := binary .separate a b
theorem combine (a : Ix C f) (b : Ix C g) :
    Emits C (fun i => Tree.atom (.combine (f i) (g i))) := binary .combine a b
theorem quotient (a : Ix C f) (b : Ix C g) :
    Emits C (fun i => Tree.atom (.quotient (f i) (g i))) := binary .quotient a b
theorem rem (a : Ix C f) (b : Ix C g) :
    Emits C (fun i => Tree.atom (.rem (f i) (g i))) := binary .rem a b

theorem seq (a : Emits C p) (b : Emits C q) :
    Emits C (fun i => Tree.seq (p i) (q i)) := (Makes.pair a b).prim .seq

theorem pair (a : Emits C p) (b : Emits C q) :
    Emits C (fun i => Tree.pair (p i) (q i)) := (Makes.pair a b).prim .pair

theorem branch (a : Emits C p) (b : Emits C q) (c : Emits C r) :
    Emits C (fun i => Tree.branch (p i) (q i) (r i)) := (Makes.pair a (Makes.pair b c)).prim .branch

theorem option (a : Emits C p) (b : Emits C q) (c : Emits C r) :
    Emits C (fun i => Tree.option (p i) (q i) (r i)) := (Makes.pair a (Makes.pair b c)).prim .option

theorem sum (a : Emits C p) (b : Emits C q) (c : Emits C r) :
    Emits C (fun i => Tree.sum (p i) (q i) (r i)) := (Makes.pair a (Makes.pair b c)).prim .sum

theorem table (a : Ix C f) (b : Emits C q) :
    Emits C (fun i => Tree.table (f i) (q i)) := (a.run.pair b).prim .table

theorem stream (a : Ix C f) (b : Emits C q) (c : Emits C r) :
    Emits C (fun i => Tree.stream (f i) (q i) (r i)) := (a.run.pair (Makes.pair b c)).prim .stream

theorem fold (a : Ix C f) (b : Emits C q) (c : Emits C r) :
    Emits C (fun i => Tree.fold (f i) (q i) (r i)) := (a.run.pair (Makes.pair b c)).prim .fold

theorem unwind (a : Emits C p) (b : Emits C q) (c : Emits C r) :
    Emits C (fun i => Tree.unwind (p i) (q i) (r i)) := (Makes.pair a (Makes.pair b c)).prim .unwind

theorem repeatUntil (a : Ix C f) (b : Emits C q) (c : Emits C r) :
    Emits C (fun i => Tree.repeatUntil (f i) (q i) (r i)) := (a.run.pair (Makes.pair b c)).prim .repeatUntil

theorem alarm (a : Ix C f) (b : Emits C q) :
    Emits C (fun i => Tree.alarm (f i) (q i)) := (a.run.pair b).prim .alarm

theorem fixed (p : Twin.Tree) : Emits C (fun _ => p) := by
  induction p with
  | atom op => exact leaf op
  | seq _ _ a b => exact seq a b
  | pair _ _ a b => exact pair a b
  | branch _ _ _ a b c => exact branch a b c
  | option _ _ _ a b c => exact option a b c
  | sum _ _ _ a b c => exact sum a b c
  | table n _ b => exact table (Ix.const n) b
  | stream n _ _ b c => exact stream (Ix.const n) b c
  | fold n _ _ b c => exact fold (Ix.const n) b c
  | unwind _ _ _ a b c => exact unwind a b c
  | repeatUntil n _ _ b c => exact repeatUntil (Ix.const n) b c
  | alarm n _ b => exact alarm (Ix.const n) b

end Emits

namespace Coins
variable {p q : C → Draw}

theorem empty : Coins C (fun _ => Draw.empty) := ⟨.atom .empty,fun _ => rfl,Allows.const 1,Under.atom (Bits.const 0)⟩
theorem fair : Coins C (fun _ => Draw.fair) := ⟨.atom .fair,fun _ => rfl,Allows.const 1,Under.atom (Bits.const 0)⟩
theorem both (a : Coins C p) (b : Coins C q) :
    Coins C (fun i => Draw.pair (p i) (q i)) := (Makes.pair a b).prim .both

theorem array (a : Ix C f) (b : Coins C p) :
    Coins C (fun i => Draw.array (f i) (p i)) := (a.run.pair b).prim .array

end Coins

end WLMI.Setup
end
