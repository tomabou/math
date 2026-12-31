import Rank2.UniformDense.Search
import Rank2.UniformDense.Write

/-! The complete width-two decomposition of one dense coefficient.
Build just two reader closures, retaining the first strip until
the output matrices have been assembled. -/
set_option autoImplicit false
namespace Rank2.UniformDense
variable {α β : Type} {w w' b b' n k r : ℕ}
open Audit.Dense
variable {K : Type} [Field K] {g : Gauge K} {m p : ℕ}
variable {a a' : Reader K n p} {A : Block n p K} {h h' : K → ℕ}
variable [DecidableEq K]

def split (h : K → ℕ) (v : Grid K n p) : Run (Pair K n p) :=
  let a := read h v
  tick 6 <| pass (search h a) fun d =>
  pass (draw h a d) fun s =>
    let c := reduced h a s
    tick 8 <| pass (search h c) fun e =>
    pass (draw h c e) fun t =>
    write h s t

def splitW (n p : ℕ) :=
  6 + (searchW n p 5+4 + (drawW n p 5+4 +
    (8 + (searchW n p 37+4 + (drawW n p 37+4 + writeW n)))))

theorem split_ok (v : Grid K n p) (ha : Small g b (block v)) (hr : (block v).rank ≤ 2) :
    Post (split (height g) v) (splitW n p) (ceiling b)
      (fun z => Pieces g (ceiling b) (block v) (panels z)) := by
  have hx := original v ha
  unfold split splitW
  apply Post.mono (b:=max (b+2) (max (2*b+6)
    (max (stage b+2) (max (2*stage b+6) (ceiling b))))) _ le_rfl
    (by unfold stage ceiling;omega)
  apply Post.tick
  apply hx.search_ok.pass
  intro d hd
  apply (hx.draw_ok d).pass
  intro s hs
  have hc := hx.reduced_ok hs
  apply Post.tick
  apply hc.search_ok.pass
  intro e he
  apply (hc.draw_ok e).pass
  intro t ht
  exact hs.write_ok ht hr hd he

theorem split_same (v : Grid K n p) : Same (split h v) (split h' v) := by
  have ha := read_same h h' v
  unfold split
  apply Same.tick
  apply (search_same ha).pass
  intro d
  apply (draw_same ha d).pass
  intro s
  have hc := reduced_same (h:=h) (h':=h') ha s
  apply Same.tick
  apply (search_same hc).pass
  intro e
  apply (draw_same hc e).pass
  intro t
  exact write_same s t

theorem split_linear (hn : 0 < n) (hp : 0 < p) :
    splitW n p + 32 ≤ 700*(n*p) := by
  have h₁ := Nat.le_mul_of_pos_right n hp
  have h₂ := Nat.le_mul_of_pos_left p hn
  have h₃ := Nat.mul_pos hn hp
  unfold splitW searchW drawW writeW fillW lookW
  ring_nf
  omega

end Rank2.UniformDense
