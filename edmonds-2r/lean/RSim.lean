import RSimLoop

/-! # Uniform simulation of any realized address program

A structural induction on one source command yields one finite
target command. Its inputs contain the environment, degree bound and
virtual tape. The construction never inspects the dimensions or the
number of loop iterations while choosing syntax. The initial virtual
tape may itself be supplied by a preceding command.
-/

set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

namespace TapeSim
variable {rep : Family} {a b : Cmd}

/-- The second command sees the original environment and the first
result. Its virtual tape is the one returned by the first command. -/
private def bindInput : Term :=
  let old := left .arg
  let ans := right .arg
  pack (pack (left old) (left ans)) (pack (left (right old)) (right ans))

namespace Compiles

def bind (ha : Compiles rep a) (hb : Compiles rep b) : Compiles rep (.bind a b) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨.bind A (.call bindInput B),?_⟩
  intro env n buf d ok
  rw [Cmd.erase,Cmd.erase,carry_bind]
  apply (hA env n buf d ok).bind
  rintro z y ⟨e,hy⟩
  change y.fst = z.1 at e
  change Same _ (carry (b.erase (.pair env z.1)) z.2)
    (B.erase (frame (.pair env y.fst) n y.snd))
  rw [e]
  exact hB _ _ _ _ hy

def branch (x : Term) (ha : Compiles rep a) (hb : Compiles rep b) :
    Compiles rep (.branch x a b) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨.branch (.compose x (left .arg)) A B,?_⟩
  intro env n buf d ok
  change Same _ (carry (if (x.eval env).bool then a.erase env else b.erase env) buf)
    (if (x.eval env).bool then A.erase (frame env n d) else B.erase (frame env n d))
  split
  · exact hA _ _ _ _ ok
  · exact hB _ _ _ _ ok

def call (x : Term) (ha : Compiles rep a) : Compiles rep (.call x a) := by
  obtain ⟨A,hA⟩ := ha
  refine ⟨.call (pack (.compose x (left .arg)) (right .arg)) A,?_⟩
  exact fun env n buf d ok => hA (x.eval env) n buf d ok

def ofCmd (ops : SimPrimitives rep) : (c : Cmd) → Compiles rep c
  | .ret x => ret x
  | .gate op x y => gate ops op x y
  | .test x => test ops x
  | .visit => visit
  | .bind a b => bind (ofCmd ops a) (ofCmd ops b)
  | .branch x a b => branch x (ofCmd ops a) (ofCmd ops b)
  | .loop n x b f => loop n x (ofCmd ops b) (ofCmd ops f)
  | .call x c => call x (ofCmd ops c)

end Compiles
end TapeSim

open TapeSim
variable {E : Type} {γ : Env E} {b : E → ℕ}
    {rep : ∀ n, Image (Representation n)} {buf : ∀ w, Array (Representation (b w))}
    {X : E → Type} {p : ∀ w, Job (X w)} {R : ∀ w, Image (X w)}

/-- Simulation preserves realizability, including every virtual visit
and every additional base-field request. The output has the same image
as in the original code. -/
def Makes.simulate (h : Makes γ p R) (ops : SimPrimitives rep)
    (hb : Num γ b) (data : Reads γ (fun w => array (rep (b w)) (buf w))) :
    Makes γ (fun w => Job.simulate (p w) (buf w)) R := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨n,hn⟩ := hb
  obtain ⟨d,hd⟩ := data
  obtain ⟨code,ok⟩ := Compiles.ofCmd ops c
  let setup := pack .arg (pack n d)
  let drop := left (right .arg)
  refine ⟨.bind (.call setup code) (.ret drop),?_⟩
  intro w
  apply ((hc w).simulate (buf w)).through
  have start : setup.eval (γ w) = frame (γ w) (b w) (d.eval (γ w)) := by
    change Word.pair (γ w) (.pair (n.eval (γ w)) (d.eval (γ w))) = _
    rw [show n.eval (γ w) = .num (b w) from hn w]
    rfl
  rw [← TapeSim.forget,Cmd.erase,Cmd.erase,start]
  apply (ok (γ w) (b w) (buf w) _ (hd w)).bind
  exact fun _ _ z => .ret z.1

/-- A realized initialization supplies the starting tape to the same
simulator, with no assumptions on how many virtual gates will follow. -/
def Makes.runAuxOfInit {n : E → ℕ} (h : Makes γ p R) (ops : SimPrimitives rep)
    (hb : Num γ b) (init : Makes γ (fun w => Job.initSim (b w) (n w))
      (fun w => array (rep (b w)))) :
    Makes γ (fun w => Job.runAux (b w) (n w) (p w)) R := by
  unfold Job.runAux
  refine init.bind ?_
  intro D δ σ pull xs data
  exact (h.sub pull).simulate ops (hb.sub pull) data

end SymbolicRank.Indexed
