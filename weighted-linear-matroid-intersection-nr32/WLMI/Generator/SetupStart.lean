import WLMI.SetupHeight.Rules
import WLMI.Language.SetupRun

/-!
# Quantitative contexts for composing generators

Inputs have a scale S ≥ 2 and a multiplicity W ≥ 1. The cost allowance
is W times a fixed polynomial in S. The polynomial degree is uniform on
the entire context. At top level S is logarithmic in the two dimensions.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

structure Zone where
  ι : Type
  dom : SortTag
  key : ι → dom.El
  S : ι → ℕ
  W : ι → ℕ
  large : ∀ i, 2 ≤ S i
  pos : ∀ i, 1 ≤ W i

instance : CoeSort Zone Type := ⟨Zone.ι⟩

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

abbrev Zone.input (C : Zone) := SortTag.num ⊠ₛ C.dom
def Zone.data (C : Zone) (i : C) : C.input.El := (C.S i,C.key i)

def Short (C : Zone) (f : C → ℕ) := ∃ k : ℕ, ∀ i, f i ≤ C.S i ^ k
def Bits (C : Zone) (f : C → ℕ) := ∃ g, Short C g ∧ ∀ i, f i ≤ 2 ^ g i
def Allows (C : Zone) (f : C → ℕ) := ∃ g, Short C g ∧ ∀ i, f i ≤ C.W i * g i

theorem Zone.p (C : Zone) (i : C) : 0 < C.S i := Nat.lt_of_succ_lt (C.large i)

theorem Short.const (n : ℕ) : Short C (fun _ => n) :=
  ⟨n,fun i => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (C.large i) _)⟩

theorem Short.scale : Short C C.S := ⟨1,by simp⟩

theorem Short.down (hv : Short C f) (h : ∀ i, g i ≤ f i) : Short C g := by
  obtain ⟨k,hk⟩ := hv
  exact ⟨k,fun i => (h i).trans (hk i)⟩

theorem Short.mul (a : Short C f) (b : Short C g) : Short C (fun i => f i*g i) := by
  obtain ⟨m,hm⟩ := a
  obtain ⟨n,hn⟩ := b
  exact ⟨m+n,fun i => by rw [pow_add]; exact Nat.mul_le_mul (hm i) (hn i)⟩

theorem Short.add (a : Short C f) (b : Short C g) : Short C (fun i => f i+g i) := by
  obtain ⟨m,hm⟩ := a
  obtain ⟨n,hn⟩ := b
  refine ⟨m+n+1,fun i => ?_⟩
  have e := (hm i).trans (Nat.pow_le_pow_right (C.p i) (Nat.le_add_right m n))
  have u := (hn i).trans (Nat.pow_le_pow_right (C.p i) (Nat.le_add_left n m))
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ (C.large i))
  dsimp only; omega

theorem Short.pow (a : Short C f) (n : ℕ) : Short C (fun i => f i^n) := by
  obtain ⟨k,hk⟩ := a
  exact ⟨k*n,fun i => by rw [pow_mul]; exact Nat.pow_le_pow_left (hk i) n⟩

theorem Short.bits (a : Short C f) : Bits C f := ⟨f,a,fun _ => Nat.lt_two_pow_self.le⟩
theorem Short.allows (a : Short C f) : Allows C f := ⟨f,a,fun i => Nat.le_mul_of_pos_left _ (C.pos i)⟩

theorem Bits.const (n : ℕ) : Bits C (fun _ => n) := (Short.const n).bits

theorem Bits.down (hv : Bits C f) (h : ∀ i, g i ≤ f i) : Bits C g := by
  obtain ⟨z,e,hz⟩ := hv
  exact ⟨z,e,fun i => (h i).trans (hz i)⟩

theorem Bits.mul (a : Bits C f) (b : Bits C g) : Bits C (fun i => f i*g i) := by
  obtain ⟨x,hx,ex⟩ := a
  obtain ⟨y,hy,ey⟩ := b
  exact ⟨_,hx.add hy,fun i => by rw [pow_add]; exact Nat.mul_le_mul (ex i) (ey i)⟩

theorem Bits.add (a : Bits C f) (b : Bits C g) : Bits C (fun i => f i+g i) := by
  obtain ⟨x,hx,ex⟩ := a
  obtain ⟨y,hy,ey⟩ := b
  refine ⟨_,(hx.add hy).add (Short.const 1),fun i => ?_⟩
  rw [pow_succ]
  have h := (ex i).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right (x i) (y i)))
  have k := (ey i).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left (y i) (x i)))
  dsimp only; omega

theorem Bits.pow (a : Bits C f) (b : Short C g) : Bits C (fun i => f i ^ g i) := by
  obtain ⟨x,hx,ex⟩ := a
  exact ⟨_,hx.mul b,fun i => by rw [pow_mul]; exact Nat.pow_le_pow_left (ex i) _⟩

theorem Allows.const (n : ℕ) : Allows C (fun _ => n) := (Short.const n).allows

theorem Allows.down (hv : Allows C f) (h : ∀ i, g i ≤ f i) : Allows C g := by
  obtain ⟨z,e,hz⟩ := hv
  exact ⟨z,e,fun i => (h i).trans (hz i)⟩

theorem Allows.add (a : Allows C f) (b : Allows C g) : Allows C (fun i => f i+g i) := by
  obtain ⟨x,hx,ex⟩ := a
  obtain ⟨y,hy,ey⟩ := b
  exact ⟨_,hx.add hy,fun i => by rw [mul_add]; exact Nat.add_le_add (ex i) (ey i)⟩

theorem Allows.mul (a : Allows C f) (b : Short C g) : Allows C (fun i => f i*g i) := by
  obtain ⟨x,hx,ex⟩ := a
  exact ⟨_,hx.mul b,fun i => by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (ex i)⟩

theorem Allows.bound (a : Allows C f) :
    ∃ k : ℕ, ∀ i, f i ≤ C.W i * C.S i^k := by
  obtain ⟨_,⟨k,hk⟩,ex⟩ := a
  exact ⟨k,fun i => (ex i).trans (Nat.mul_le_mul_left _ (hk i))⟩

end WLMI.Setup
end

/-! # From a single input description to uniformly fast generation -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

/-- Uniform bound on literal magnitudes and the smaller operands of
executed products. A context extension may supply arbitrary handles. -/
def Under (C : Zone) (p : Gen X Y) (u : C → X.El) : Prop :=
  ∃ g, Short C g ∧ ∀ i, SafeGen (g i) p (u i)

namespace Under

variable {p : Gen X Y} {u : C → X.El}

theorem bound (h : Under C p u) : ∃ d : ℕ, ∀ i, SafeGen (C.S i^d) p (u i) := by
  obtain ⟨_,⟨d,hd⟩,hh⟩ := h
  exact ⟨d,fun i => (hh i).mono (hd i)⟩

theorem atom {a : Prim X Y} (h : Bits C (fun i => WeightBits.SetupBits.charge a (u i))) :
    Under C (.atom a) u := by
  obtain ⟨_,hb,h⟩ := h
  exact ⟨_,hb,fun i => SafeGen.atom.mpr (h i)⟩

theorem seq {q : Gen Y Z} {v : C → Y.El} (a : Under C p u)
    (b : Under C q v) (e : ∀ i, (p.run (u i)).1 = v i) :
    Under C (p.seq q) u := by
  obtain ⟨_,hp,sp⟩ := a
  obtain ⟨_,hq,sq⟩ := b
  refine ⟨_,hp.add hq,fun i => SafeGen.seq.mpr ⟨(sp i).mono (Nat.le_add_right ..),?_⟩⟩
  rw [e]
  exact (sq i).mono (Nat.le_add_left ..)

theorem pair {q : Gen X Z} (a : Under C p u) (b : Under C q u) :
    Under C (p.pair q) u := by
  obtain ⟨_,hp,sp⟩ := a
  obtain ⟨_,hq,sq⟩ := b
  exact ⟨_,hp.add hq,fun i => SafeGen.pair.mpr
    ⟨(sp i).mono (Nat.le_add_right ..),(sq i).mono (Nat.le_add_left ..)⟩⟩

theorem branch {b : Gen X .bit} {q : Gen X Y}
    (hb : Under C b u) (a : Under C p u) (c : Under C q u) :
    Under C (b.branch p q) u := by
  obtain ⟨_,ht,st⟩ := hb
  obtain ⟨_,hp,sp⟩ := a
  obtain ⟨_,hq,sq⟩ := c
  refine ⟨_,ht.add (hp.add hq),fun i => SafeGen.branch.mpr
    ⟨(st i).mono (Nat.le_add_right ..),?_⟩⟩
  split
  · exact (sp i).mono (by omega)
  · exact (sq i).mono (by omega)

end Under

structure Generation (C : Zone) (e : Gen C.input Y) : Prop where
  cost : Allows C (fun i => (e.run (C.data i)).2)
  safe : Under C e C.data

theorem Generation.bound {e : Gen C.input Y} (h : Generation C e) :
    ∃ k : ℕ, ∀ i, (e.run (C.data i)).2 ≤ C.W i * C.S i^k := h.cost.bound

def Makes (C : Zone) (Y : SortTag) (f : C → Y.El) :=
  ∃ e : Gen C.input Y, (∀ i, (e.run (C.data i)).1 = f i) ∧
    Generation C e

abbrev Emits (C : Zone) (f : C → Twin.Tree) := Makes C .tree f
abbrev Coins (C : Zone) (f : C → Twin.Draw) := Makes C .draw f
abbrev Test (C : Zone) (p : C → Prop) [DecidablePred p] :=
  Makes C .bit (fun i => decide (p i))

structure Ix (C : Zone) (f : C → ℕ) : Prop where
  run : Makes C .num f
  bits : Bits C f

namespace Makes
open Model (addCost)

variable {u : C → X.El} {v : C → Y.El}

theorem intro {g : C → ℕ} (p : Gen C.input X) (t : Allows C g) (s : Under C p C.data)
    (h : ∀ i, (p.run (C.data i)).1 = u i ∧ (p.run (C.data i)).2 ≤ g i) :
    Makes C X u := ⟨p,fun i => (h i).1,t.down (fun i => (h i).2),s⟩

theorem change {v : C → X.El} (h : Makes C X u) (e : ∀ i, u i = v i) :
    Makes C X v := (funext e : u = v) ▸ h

theorem pair (a : Makes C X u) (b : Makes C Y v) :
    Makes C (X ⊠ₛ Y) (fun i => (u i,v i)) := by
  obtain ⟨p,hp,ep,sp⟩ := a
  obtain ⟨q,hq,eq,sq⟩ := b
  exact ⟨.pair p q,fun i => Prod.ext (hp i) (hq i),(ep.add eq).add (Allows.const 1),sp.pair sq⟩

theorem prim (b : Prim X Y) (a : Makes C X u)
    (h : Bits C (fun i => WeightBits.SetupBits.charge b (u i)) := by exact Bits.const 0) :
    Makes C Y (fun i => b.eval (u i)) := by
  obtain ⟨p,hp,ep,sp⟩ := a
  refine ⟨.seq p (.atom b),fun i => ?_,ep.add (Allows.const (Gen.ticks b)),sp.seq (Under.atom h) hp⟩
  simp only [Gen.run,addCost,hp]

theorem fst {u : C → (X ⊠ₛ Y).El} (a : Makes C (X ⊠ₛ Y) u) :
    Makes C X (fun i => (u i).1) := a.prim .fst

theorem snd {u : C → (X ⊠ₛ Y).El} (a : Makes C (X ⊠ₛ Y) u) :
    Makes C Y (fun i => (u i).2) := a.prim .snd

theorem input (C : Zone) : Makes C C.input C.data := ⟨.atom .copy,fun _ => rfl,Allows.const 1,Under.atom (Bits.const 0)⟩

theorem params (C : Zone) : Makes C C.dom C.key := (input C).snd

theorem num (n : ℕ) : Makes C .num (fun _ => n) := ⟨.atom (.num n),fun _ => rfl,Allows.const 1,Under.atom (Bits.const n)⟩
theorem bit (b : Bool) : Makes C .bit (fun _ => b) := ⟨.atom (.bit b),fun _ => rfl,Allows.const 1,Under.atom (Bits.const 0)⟩

theorem add (p : Makes C .num f) (q : Makes C .num g) :
    Makes C .num (fun i => f i + g i) := (p.pair q).prim .add

theorem sub (p : Makes C .num f) (q : Makes C .num g) :
    Makes C .num (fun i => f i - g i) := (p.pair q).prim .sub

theorem mul (p : Makes C .num f) (q : Makes C .num g) (hb : Bits C g) :
    Makes C .num (fun i => f i * g i) :=
  (p.pair q).prim .mul (hb.down fun _ => min_le_right ..)

theorem mulLeft (p : Makes C .num f) (q : Makes C .num g) (hb : Bits C f) :
    Makes C .num (fun i => f i * g i) :=
  (p.pair q).prim .mul (hb.down fun _ => min_le_left ..)

theorem le (p : Makes C .num f) (q : Makes C .num g) :
    Test C (fun i => f i ≤ g i) := (p.pair q).prim .le

theorem eq (p : Makes C .num f) (q : Makes C .num g) :
    Test C (fun i => f i = g i) := (p.pair q).prim .eq

theorem branch {b : C → Bool} {u v : C → X.El} (hb : Makes C .bit b)
    (a : Makes C X u) (c : Makes C X v) :
    Makes C X (fun i => if b i then u i else v i) := by
  obtain ⟨p,hp,ep,sp⟩ := a
  obtain ⟨q,hq,eq,sq⟩ := c
  obtain ⟨g,hg,eg,sg⟩ := hb
  apply Makes.intro (.branch g p q) (((eg.add (Allows.const 1)).add ep).add eq) (sg.branch sp sq)
  intro i
  simp only [Gen.run,addCost,hg]
  split <;> simp [hp,hq]

theorem cond {b : C → Prop} [DecidablePred b] {u v : C → X.El} (hb : Test C b)
    (a : Makes C X u) (c : Makes C X v) :
    Makes C X (fun i => if b i then u i else v i) :=
  (Makes.branch hb a c).change fun _ => by simp

end Makes

end WLMI.Setup
end

/-! # Restriction to a branch and extension by loop variables -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

theorem Allows.weight (C : Zone) : Allows C C.W :=
  ⟨_,Short.const 1,fun _ => (mul_one _).ge⟩

structure Pull (C D : Zone) (j : D → C) : Prop where
  shift : ∀ i, C.S (j i) = D.S i
  cost : Allows D (fun i => C.W (j i))
  args : Makes D C.input (fun i => C.data (j i))

variable {j : D → C}

theorem Short.pull (e : Short C f) (p : Pull C D j) :
    Short D (fun i => f (j i)) := by
  obtain ⟨k,hk⟩ := e
  exact ⟨k,fun i => by rw [←p.shift]; exact hk _⟩

theorem Bits.pull (e : Bits C f) (p : Pull C D j) :
    Bits D (fun i => f (j i)) := by
  obtain ⟨v,hv,hu⟩ := e
  exact ⟨_,hv.pull p,fun _ => hu _⟩

theorem Allows.pull (e : Allows C f) (p : Pull C D j) :
    Allows D (fun i => f (j i)) := by
  obtain ⟨v,hv,hu⟩ := e
  exact (p.cost.mul (hv.pull p)).down fun _ => hu _

theorem Makes.pull {u : C → X.El} (e : Makes C X u) (p : Pull C D j) :
    Makes D X (fun i => u (j i)) := by
  obtain ⟨a,ha,ea,sa⟩ := e
  obtain ⟨b,hb,eb,sb⟩ := p.args
  refine ⟨.seq b a,fun i => ?_,(eb.add (ea.pull p)).down (fun i => ?_),sb.seq ?_ hb⟩
  · simp only [Gen.run,Model.addCost,hb,ha]
  · simp only [Gen.run,Model.addCost,hb,le_refl]
  · obtain ⟨v,hv,h⟩ := sa
    exact ⟨_,hv.pull p,fun i => h (j i)⟩

theorem Ix.pull (e : Ix C f) (p : Pull C D j) : Ix D (fun i => f (j i)) :=
  ⟨e.run.pull p,e.bits.pull p⟩

theorem Pull.refl (C : Zone) : Pull C C id :=
  ⟨fun _ => rfl,Allows.weight C,Makes.input C⟩

theorem Pull.trans {k : E → D} (p : Pull C D j) (q : Pull D E k) :
    Pull C E (fun i => j (k i)) :=
  ⟨fun i => (p.shift (k i)).trans (q.shift i),p.cost.pull q,p.args.pull q⟩

def Zone.pick (C : Zone) (p : C → Prop) : Zone :=
  ⟨{i : C // p i},C.dom,fun i => C.key i.val,fun i => C.S i.val,fun i => C.W i.val,
    fun _ => C.large _,fun _ => C.pos _⟩

theorem Pull.pick (p : C → Prop) : Pull C (C.pick p) Subtype.val :=
  ⟨fun _ => rfl,Allows.weight _,Makes.input _⟩

def Zone.more (C : Zone) (X : SortTag) {I : Type} (j : I → C) (f : I → X.El) : Zone :=
  ⟨I,C.input ⊠ₛ X,fun i => (C.data (j i),f i),fun i => C.S (j i),fun i => C.W (j i),
    fun _ => C.large _,fun _ => C.pos _⟩

theorem Pull.more (X : SortTag) {I : Type} (j : I → C) (f : I → X.El) :
    Pull C (C.more X j f) j :=
  ⟨fun _ => rfl,Allows.weight (C.more X j f),(Makes.params (C.more X j f)).fst⟩

theorem Makes.extra (X : SortTag) {I : Type} (j : I → C) (f : I → X.El) :
    Makes (C.more X j f) X f := (Makes.params (C.more X j f)).snd

theorem Makes.split {p : C → Prop} [DecidablePred p] {v : C → X.El} (h : Test C p)
    (a : Makes (C.pick p) X (fun i => v i.val))
    (b : Makes (C.pick fun i => ¬p i) X (fun i => v i.val)) :
    Makes C X v := by
  obtain ⟨r,hr,er,sr⟩ := h
  obtain ⟨u,hu,eu,su⟩ := a
  obtain ⟨w,hw,ew,sw⟩ := b
  obtain ⟨x,hx⟩ := eu.bound
  obtain ⟨y,hy⟩ := ew.bound
  have ex : Allows C (fun i => C.W i*C.S i^x) :=
    (Allows.weight C).mul (Short.scale.pow x)
  have ey : Allows C (fun i => C.W i*C.S i^y) :=
    (Allows.weight C).mul (Short.scale.pow y)
  refine Makes.intro (.branch r u w) ((er.add (Allows.const 1)).add (ex.add ey)) ?_ ?_
  · obtain ⟨k,hk⟩ := su.bound
    obtain ⟨l,hl⟩ := sw.bound
    obtain ⟨v,hv,h⟩ := sr
    refine ⟨_,hv.add ((Short.scale.pow k).add (Short.scale.pow l)),fun i =>
      SafeGen.branch.mpr ⟨(h i).mono (Nat.le_add_right ..),?_⟩⟩
    simp only [hr,decide_eq_true_eq]
    by_cases hi : p i
    · rw [ite_eq_left hi]
      exact (hk ⟨i,hi⟩).mono (show C.S i^k ≤ _ by omega)
    · rw [ite_eq_right hi]
      exact (hl ⟨i,hi⟩).mono (show C.S i^l ≤ _ by omega)
  intro i
  simp only [Gen.run,Model.addCost,hr,decide_eq_true_eq]
  by_cases hi : p i
  · rw [ite_eq_left hi]
    exact ⟨hu ⟨i,hi⟩,Nat.add_le_add_left ((hx ⟨i,hi⟩).trans (Nat.le_add_right ..)) _⟩
  · rw [ite_eq_right hi]
    exact ⟨hw ⟨i,hi⟩,Nat.add_le_add_left ((hy ⟨i,hi⟩).trans (Nat.le_add_left ..)) _⟩

end WLMI.Setup
end

/-! # A stage invariant for a polylogarithmic number of assembly steps -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

def Gen.frame (X Y : SortTag) :
    Gen ((.num ⊠ₛ X) ⊠ₛ Y) (.num ⊠ₛ (.num ⊠ₛ X) ⊠ₛ Y) :=
  .pair (.seq (.atom .fst) (.atom .fst)) (.atom .copy)

@[simp] theorem Gen.frame_safe (X Y : SortTag) (x : ((.num ⊠ₛ X) ⊠ₛ Y).El) :
    SafeGen k (Gen.frame X Y) x := by simp [Gen.frame,WeightBits.SetupBits.charge]

theorem Gen.iterations_ok {A : Type} {g : ℕ → A → A × ℕ} {v : A × ℕ} {f : ℕ → A}
    (hi : v.1 = f 0) (hs : ∀ k < n, (g k (f k)).1 = f (k+1) ∧ (g k (f k)).2 ≤ a) :
    (iterations g v n).1 = f n ∧ (iterations g v n).2 ≤ v.2+1+(a+4)*n := by
  induction n with
  | zero => simp [iterations,Model.addCost,hi,add_comm]
  | succ n ih =>
    obtain ⟨h,hb⟩ := ih (fun k e => hs k (by omega))
    simp only [iterations,Model.addCost,h,mul_add,mul_one]
    exact ⟨(hs _ (by omega)).1,by have := (hs n (Nat.lt_succ_self n)).2; omega⟩

theorem Makes.iterate {n : C → ℕ} {v : C → ℕ → Y.El}
    (hn : Makes C .num n) (hs : Short C n)
    (a : Makes C Y (fun i => v i 0))
    (b : ∀ {D : Zone} {j : D → C}, Pull C D j →
      ∀ (k : D → ℕ), Ix D k → Short D k → (∀ i, k i < n (j i)) →
        Makes D Y (fun i => v (j i) (k i)) → Makes D Y (fun i => v (j i) (k i+1))) :
    Makes C Y (fun i => v i (n i)) := by
  let I := (i : C) × Fin (n i)
  let j := fun i : I => i.1
  let idx := fun i : I => i.2.val
  let st := fun i : I => (idx i,v (j i) (idx i))
  let D := C.more (.num ⊠ₛ Y) j st
  have p : Pull C D j := Pull.more (.num ⊠ₛ Y) j st
  have state : Makes D (.num ⊠ₛ Y) st := Makes.extra (.num ⊠ₛ Y) j st
  have hidx : Short D idx := (hs.pull p).down fun i => i.2.isLt.le
  obtain ⟨q,hq,eq,sq⟩ := b p idx ⟨state.fst,hidx.bits⟩ hidx (fun i => i.2.isLt) state.snd
  obtain ⟨e,he⟩ := eq.bound
  obtain ⟨z,hz,ez,sz⟩ := a
  obtain ⟨t,ht,et,st⟩ := hn
  let body := (Gen.frame C.dom (.num ⊠ₛ Y)).seq q
  have ef := ((Allows.const 4).add ((Allows.weight C).mul (Short.scale.pow e))).add (Allows.const 4)
  apply Makes.intro (.fold t z body) ((et.add (Allows.const 1)).add
    ((ez.add (Allows.const 1)).add (ef.mul hs)))
  · obtain ⟨m,hm⟩ := sq.bound
    obtain ⟨v₁,h₁,g₁⟩ := st
    obtain ⟨v₂,h₂,g₂⟩ := sz
    refine ⟨_,(h₁.add h₂).add (Short.scale.pow m),fun i => ?_⟩
    apply SafeGen.fold (u:=v i) ((g₁ i).mono (by omega)) ((g₂ i).mono (by omega))
      (ht i) (hz i)
    intro k hk
    let u : I := ⟨i,k,hk⟩
    exact ⟨hq u,SafeGen.seq.mpr ⟨Gen.frame_safe _ _ _,(hm u).mono (Nat.le_add_left ..)⟩⟩
  intro i
  simp only [Gen.run,Model.addCost,ht]
  have r := Gen.iterations_ok (v:=z.run (C.data i)) (f:=v i)
    (g:=fun k y => body.run (C.data i,k,y)) (n:=n i) (a:=4+C.W i*C.S i^e) (hz i)
    (by
      intro k hk
      let u : I := ⟨i,k,hk⟩
      have hu := hq u
      have hh := he u
      simp only [body,Gen.run,Zone.data,Model.addCost]
      exact ⟨hu,Nat.add_le_add_left hh _⟩)
  exact ⟨r.1,Nat.add_le_add_left r.2 _⟩

end WLMI.Setup
end

/-!
# Computing the scale used by the generator

Double until the threshold is reached and then keep the accumulator
unchanged. We also pay for the remaining iterations of this first
linear scan. The power of two never exceeds twice the larger
dimension, with the empty shape using the initial value 1.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Setup
open Twin (Tree Instruction Draw)

variable {X Y Z U V A B : SortTag}

variable {C D E : Zone} {f g h : C → ℕ} {m n a b k : ℕ}

open Model (addCost)
namespace Start
abbrev pairTag := SortTag.num ⊠ₛ .num
abbrev stepTag := SortTag.num ⊠ₛ .num ⊠ₛ pairTag

def step : Gen stepTag pairTag :=
  let state : Gen stepTag pairTag := .seq (.atom .snd) (.atom .snd)
  let count := state.seq (.atom .fst)
  let threshold := state.seq (.atom .snd)
  .branch (.seq (.pair (.atom .fst) threshold) (.atom .le)) state
    (.pair (.seq (.pair count (.atom (.num 1))) (.atom .add))
      (.seq (.pair threshold (.atom (.num 2))) (.atom .mul)))

def count : Gen .num pairTag :=
  .fold (.atom .copy) (.pair (.atom (.num 2)) (.atom (.num 1))) step

def peak : Gen pairTag .num :=
  .branch (.seq (.pair (.atom .fst) (.atom .snd)) (.atom .le)) (.atom .snd) (.atom .fst)

def setup : Gen pairTag (.num ⊠ₛ pairTag) :=
  .pair (.seq peak (.seq count (.atom .fst))) (.atom .copy)

def state (m k : ℕ) : ℕ × ℕ := (min (Nat.clog 2 m) k + 2, 2 ^ min (Nat.clog 2 m) k)

theorem step_run (m k v u : ℕ) : step.run (m,k,v,u) =
    addCost 7 (if decide (m ≤ u) then ((v,u),2) else ((v+1,u*2),13)) := rfl

theorem step_ok (m k : ℕ) :
    (step.run (m,k,state m k)).1 = state m (k+1) ∧ (step.run (m,k,state m k)).2 ≤ 24 := by
  unfold state
  rw [step_run]
  simp only [decide_eq_true_eq]
  by_cases h : Nat.clog 2 m ≤ k
  · rw [min_eq_left h,min_eq_left (by omega : Nat.clog 2 m ≤ k+1),
      ite_eq_left (Nat.le_pow_clog (by decide : 1 < 2) m)]
    exact ⟨rfl,by simp [addCost]⟩
  have ht := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (lt_of_not_ge h)
  rw [min_eq_right (by omega : k ≤ Nat.clog 2 m),min_eq_right (by omega : k+1 ≤ Nat.clog 2 m),
    ite_eq_right (not_le.mpr ht),pow_succ]
  exact ⟨rfl,by simp [addCost]⟩

theorem count_ok (m : ℕ) :
    (count.run m).1.1 = Nat.clog 2 m + 2 ∧ (count.run m).2 ≤ 28*m+6 := by
  have h := Gen.iterations_ok (n:=m) (g:=fun k s => step.run (m,k,s)) (f:=state m)
    (v:=((2,1),3)) (a:=24) (by simp [state]) (fun k _ => step_ok m k)
  constructor
  · exact (congrArg Prod.fst h.1).trans (by
      simp only [state,min_eq_left (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le : m ≤ 2^m))])
  exact (Nat.add_le_add_left h.2 2).trans (by dsimp; omega)

theorem peak_ok (r n : ℕ) : peak.run (r,n) = (max r n,6) := by
  change addCost 5 (if decide (r ≤ n) then (n,1) else (r,1)) = _
  simp only [decide_eq_true_eq,max_def]
  split <;> rfl

theorem setup_ok (r n : ℕ) :
    (setup.run (r,n)).1 = (Nat.clog 2 (max r n)+2,r,n) ∧
      (setup.run (r,n)).2 ≤ 28*max r n+15 := by
  change ((count.run (peak.run (r,n)).1).1.1,r,n) = _ ∧
    (peak.run (r,n)).2 + ((count.run (peak.run (r,n)).1).2 + 1) + 1 + 1 ≤ _
  rw [peak_ok,(count_ok _).1]
  exact ⟨rfl,by dsimp; have := (count_ok (max r n)).2; omega⟩

theorem step_safe (m k v u : ℕ) : SafeGen 1 step (m,k,v,u) := by
  rw [step,SafeGen.branch]
  simp [WeightBits.SetupBits.charge,Gen.run,Prim.eval,Model.addCost]

theorem count_safe (m : ℕ) : SafeGen 1 count m := by
  apply SafeGen.fold (u:=state m) (n:=m)
  · simp [WeightBits.SetupBits.charge]
  · simp [WeightBits.SetupBits.charge]
  · rfl
  · simp [state,Gen.run,Prim.eval]
  · exact fun i _ => ⟨(step_ok m i).1,step_safe _ _ _ _⟩

theorem setup_safe (r n : ℕ) : SafeGen 1 setup (r,n) := by
  have hp : SafeGen 1 peak (r,n) := by
    rw [peak,SafeGen.branch]
    simp [WeightBits.SetupBits.charge]
  exact SafeGen.pair.mpr ⟨SafeGen.seq.mpr ⟨hp,
    SafeGen.seq.mpr ⟨count_safe _,by simp [WeightBits.SetupBits.charge]⟩⟩,
    by simp [WeightBits.SetupBits.charge]⟩

end Start

end WLMI.Setup
end
