import RSimPrim

/-! # The simulated loop

The state for the new loop pairs the source state with a virtual tape.
The original loop counter, control flag and visit are retained. Before
the body executes, a fixed expression reconstructs its original input
environment and passes the current tape. The return expression puts
the control flag back at the top of the pair so early exit works in
the same way. A separate expression passes the final tape to the
finishing command on exhaustion.
-/

set_option autoImplicit false
namespace SymbolicRank.Indexed.TapeSim
open Uniform

private def bodyInput : Term :=
  let old := left .arg
  let count := left (right .arg)
  let state := right (right .arg)
  let env := pack (left old) (pack count (left state))
  pack env (pack (left (right old)) (right state))

private def bodyResult : Term :=
  let result := right .arg
  let y := left result
  pack (left y) (pack (right y) (right result))

private def step (body : Cmd) : Cmd :=
  .bind (.call bodyInput body) (.ret bodyResult)

private def finish (last : Cmd) : Cmd :=
  let old := left .arg
  let state := right .arg
  let env := pack (left old) (left state)
  .call (pack env (pack (left (right old)) (right state))) last

private theorem step_erase (body : Cmd) (env d : Word) (n k : ℕ) (state : Word) :
    (step body).erase (.pair (frame env n d) (.pair (.num k) state)) =
      (body.erase (frame (.pair env (.pair (.num k) state.fst)) n state.snd) >>= fun y =>
        pure (.pair y.fst.fst (.pair y.fst.snd y.snd))) := rfl

variable {rep : Family} {b f body last : Cmd}

private theorem unroll_correct (hb : Implements rep b body) (hf : Implements rep f last)
    (env : Word) (n : ℕ) (d : Word) (k : ℕ) (state : Word) (buf : Buffer n)
    (ok : array (rep n) buf state.snd) :
    Same (pair Atom (array (rep n)))
      (carry (Cmd.unroll b.erase f.erase env k state.fst) buf)
      (Cmd.unroll (step body).erase (finish last).erase (frame env n d) k state) := by
  induction k generalizing state buf with
  | zero => exact hf (.pair env state.fst) n buf state.snd ok
  | succ k ih =>
    rw [Cmd.unroll,Cmd.unroll]
    refine .advance ?_
    intro _
    let u := Word.pair env (.pair (.num k) state.fst)
    let v := Word.pair (frame env n d) (.pair (.num k) state)
    change Same _ (carry (b.erase u >>= fun next =>
        if next.fst.bool then pure next.snd
        else Cmd.unroll b.erase f.erase env k next.snd) buf)
      ((step body).erase v >>= fun next =>
        if next.fst.bool then pure next.snd
        else Cmd.unroll (step body).erase (finish last).erase (frame env n d) k next.snd)
    unfold v
    rw [carry_bind,step_erase,chain]
    apply (hb u n buf state.snd ok).bind
    rintro z y ⟨e,hy⟩
    change y.fst = z.1 at e
    change Same _ (carry (if z.1.fst.bool then pure z.1.snd
      else Cmd.unroll b.erase f.erase env k z.1.snd) z.2)
      (if y.fst.fst.bool then pure (.pair y.fst.snd y.snd)
      else Cmd.unroll (step body).erase (finish last).erase
        (frame env n d) k (.pair y.fst.snd y.snd))
    rw [e]
    split
    · exact .ret ⟨rfl,hy⟩
    · exact ih (.pair z.1.snd y.snd) z.2 hy

/-- A single target loop implements all counts and initial states. -/
def Compiles.loop (count start : Term) (hb : Compiles rep b) (hf : Compiles rep f) :
    Compiles rep (.loop count start b f) := by
  obtain ⟨body,hbody⟩ := hb
  obtain ⟨last,hlast⟩ := hf
  let init := pack (.compose start (left .arg)) (right (right .arg))
  refine ⟨.loop (.compose count (left .arg)) init (step body) (finish last),?_⟩
  intro env n buf d ok
  exact unroll_correct hbody hlast env n d (count.eval env).nat
    (.pair (start.eval env) d) buf ok

end SymbolicRank.Indexed.TapeSim
