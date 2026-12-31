import Rank2.Extension.Branch
import Rank2.Extension.Tabulate

/-! Every program admits a simulation with the same constant multiplicative
overhead as its scalar operations. The chosen simulation depends only on the
small dimension, the implementations of the scalar operations and the syntax. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {c : ℕ} {k : Kit I}
  {A B C : Wire}

def Compilable (k : Kit I) (p : Code A B) : Prop :=
  ∃ q : Machine I A B, ∀ (K L : Type) [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (s : Spectrum I K L) (c : ℕ), Correct s c k → Sim s c p q

namespace Compilable

theorem seq {p : Code A B} {q : Code B C} (h : Compilable k p) (g : Compilable k q) :
    Compilable k (p.seq q) := by
  obtain ⟨p',hp⟩ := h
  obtain ⟨q',hq⟩ := g
  exact ⟨p'.seq q',fun K L _ _ _ _ s c hk => (hp K L s c hk).seq (hq K L s c hk)⟩

theorem pair {p : Code A B} {q : Code A C} (h : Compilable k p) (g : Compilable k q) :
    Compilable k (p.pair q) := by
  obtain ⟨p',hp⟩ := h
  obtain ⟨q',hq⟩ := g
  exact ⟨Machine.pair (A := A) (B := B) (C := C) p' q',fun K L _ _ _ _ s c hk =>
    (hp K L s c hk).pair (hq K L s c hk)⟩

theorem congr {p q : Code A B} (h : Compilable k p)
    (e : ∀ (L : Type) [Field L] [DecidableEq L] (x : A L), exec p x = exec q x) :
    Compilable k q := by
  obtain ⟨p',hp⟩ := h
  exact ⟨p',fun K L _ _ _ _ s c hk => (hp K L s c hk).conseq (e L)⟩

theorem passive {p : Code A B} (q : Code (encode I A) (encode I B))
    (ho : ∀ (K L : Type) [Field K] [Field L] [DecidableEq K] [DecidableEq L]
      (s : Spectrum I K L) (i : I) (x : (encode I A) K) (v : A L), Rel s i A x v →
      Rel s i B (exec q x).val (exec p v).val ∧ (exec q x).work ≤ (exec p v).work) :
    Compilable k p :=
  ⟨Machine.passive I (A := A) (B := B) q,fun K L _ _ _ _ s c hk =>
    Sim.passive (le_trans (by decide) hk.big) (ho K L s)⟩

theorem literal (b : Bool) : Compilable k (.lit b : Code A Scalar) := by
  refine ⟨Code.pair .fst (.seq .fst (k.lit b)),?_⟩
  intro K L _ _ _ _ s c hk E x u hE hx
  refine ⟨hE,fun i hi => ⟨hi,(hk.lit b E).1 i,?_⟩⟩
  simpa only [exec,Code.run,bind_work,bind_val,Run.pure,Run.step,zero_add,
    add_zero,Nat.mul_one] using (hk.lit b E).2

theorem arithmetic (o : Arith) {a b : Code A Scalar} (h : Compilable k a)
    (g : Compilable k b) : Compilable k (Code.op o a b) := by
  have op : Compilable k (.op o .fst .snd : Code (Both Scalar Scalar) Scalar) :=
    ⟨k.bin o,fun _ _ _ _ _ _ _ _ hk => hk.bin o⟩
  apply ((h.pair g).seq op).congr
  intro L _ _ x
  simp [exec, Code.run, Run.bind,Run.pure,add_assoc,max_assoc]

theorem zero {a : Code A Scalar} (h : Compilable k a) :
    Compilable k (Code.isZero a) := by
  have op : Compilable k (.isZero .arg : Code Scalar Flag) :=
    ⟨k.zero,fun _ _ _ _ _ _ _ _ hk => hk.zero⟩
  apply (h.seq op).congr
  intro L _ _ x
  simp [exec, Code.run, Run.bind,Run.pure,Run.step]
  all_goals rfl

end Compilable
end Rank2.Extension
