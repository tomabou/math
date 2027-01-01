import RSimState

/-! # Simulating the primitive commands

The input layout of a simulated command is an environment followed
by a degree bound and a virtual tape. It returns the original word and
the current virtual tape together. The same code handles every degree
bound, every input environment and every represented tape.
-/

set_option autoImplicit false
namespace SymbolicRank.Indexed.TapeSim
open Uniform

abbrev Family := ∀ n, Image (Representation n)

def frame (env : Word) (n : ℕ) (d : Word) := Word.pair env (.pair (.num n) d)

def Implements (rep : Family) (c code : Cmd) : Prop :=
  ∀ (env : Word) (n : ℕ) (buf : Buffer n) (d : Word), array (rep n) buf d →
    Same (pair Atom (array (rep n))) (carry (c.erase env) buf)
      (code.erase (frame env n d))

def Compiles (rep : Family) (c : Cmd) : Type := {code // Implements rep c code}

/-- Projections and pairing are single primitives on word handles. -/
def left (x : Term) : Term := .apply .fst x .arg
def right (x : Term) : Term := .apply .snd x .arg
def pack (x y : Term) : Term := .apply .pair x y

/-- Turn any word into a wire, with the default prescribed by Word.slot. -/
private def asWire (x : Term) : Term :=
  let tag := Term.apply .kind x .arg
  .select (.apply .eq tag (.lit 0)) .zero
    (.select (.apply .eq tag (.lit 1)) .one (.apply .cell (.apply .pos x .arg) .arg))

private theorem asWire_eval (x : Term) (env : Word) :
    (asWire x).eval env = .wire (x.eval env).slot := by
  cases h : (x.eval env).slot <;>
    simp [asWire,Term.eval_apply,Term.eval_select,Term.eval_lit,Term.eval_zero,
      Term.eval_one,Prim.compute,Word.nat,h] <;> rfl

private structure World (rep : Family) where
  env : Word
  n : ℕ
  buf : Buffer n
  d : Word
  ok : array (rep n) buf d

variable {rep : Family}

private def root (w : World rep) := frame w.env w.n w.d

private def byWorld {c : Cmd}
    (h : Makes (root (rep := rep)) (fun w => carry (c.erase w.env) w.buf)
      (fun w => pair Atom (array (rep w.n)))) : Compiles rep c := by
  obtain ⟨code,ok⟩ := h
  exact ⟨code,fun env n buf d good => ok ⟨env,n,buf,d,good⟩⟩

private def bound (rep : Family) : Num (root (rep := rep)) (fun w => w.n) :=
  ⟨left (right .arg),fun _ => rfl⟩

private def data (rep : Family) :
    Reads (root (rep := rep)) (fun w => array (rep w.n) w.buf) :=
  ⟨right (right .arg),fun w => w.ok⟩

private def operand (rep : Family) (a : Term) :
    Wire (root (rep := rep)) (fun w => (a.eval w.env).slot) :=
  ⟨asWire (.compose a (left .arg)),fun w => asWire_eval _ (root w)⟩

namespace Compiles

def ret (x : Term) : Compiles rep (.ret x) := by
  refine ⟨.ret (pack (.compose x (left .arg)) (right (right .arg))),?_⟩
  exact fun _ _ _ _ h => .ret ⟨rfl,h⟩

def visit : Compiles rep .visit := by
  refine ⟨.bind .visit (.ret (pack (.lit 0) (right (right (left .arg))))),?_⟩
  exact fun _ _ _ _ h => .advance fun _ => .ret ⟨rfl,h⟩

def gate (ops : SimPrimitives rep) (op : Gate) (a b : Term) :
    Compiles rep (.gate op a b) := by
  apply byWorld
  simp only [Cmd.erase,carry]
  refine (Makes.readSim ops (bound rep) (data rep) (operand rep a)).bind ?_
  intro D₁ δ₁ σ₁ s₁ x hx
  refine ((Makes.readSim ops (bound rep) (data rep) (operand rep b)).sub s₁).bind ?_
  intro D₂ δ₂ σ₂ s₂ y hy
  have s := s₁.trans s₂
  refine (ops.gate op ((bound rep).sub s) (hx.sub s₂) hy).bind ?_
  intro D₃ δ₃ σ₃ s₃ z hz
  refine (Makes.visit δ₃).bind ?_
  intro D₄ δ₄ σ₄ s₄ _ _
  have prev := (data rep).sub (s.trans (s₃.trans s₄))
  exact Makes.pure (prev.arraySize.cell.join (prev.arrayPush (hz.sub s₄)))

def test (ops : SimPrimitives rep) (a : Term) : Compiles rep (.test a) := by
  apply byWorld
  simp only [Cmd.erase,carry]
  refine (Makes.readSim ops (bound rep) (data rep) (operand rep a)).bind ?_
  intro D₁ δ₁ σ₁ s₁ x hx
  refine (ops.test ((bound rep).sub s₁) hx).bind ?_
  intro D₂ δ₂ σ₂ s₂ ans flag
  refine (Makes.visit δ₂).bind ?_
  intro D₃ δ₃ σ₃ s₃ _ _
  exact Makes.pure ((flag.sub s₃).join ((data rep).sub (s₁.trans (s₂.trans s₃))))

end Compiles
end SymbolicRank.Indexed.TapeSim
