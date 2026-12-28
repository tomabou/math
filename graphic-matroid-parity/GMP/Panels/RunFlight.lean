import GMP.Panels.ShortResult

/-!
# A complete short-regime descent

The loop walks strictly downward, even after a new auxiliary check
displaces an old one. An interruption either changes a known color
or consumes one remaining repair. Otherwise the loop has reached a
source pair along a complete main route.
-/

namespace GMP.Panels.Short.Protocol

open GMP.Cost Colors Dispatch Stack

variable {S : Type} {n : ℕ} {B : Board (Fin n)} {q : Directory S}
  {L : Guide B} {C : Catalog q n} {H : Tools S} {I : Inspect S}
  (P : Protocol L C H I)
  {u : Front (Fin n)} {i j x y : Fin n} {s : Desk S} {a : Buffer} {m : Bool × Issue}

theorem run_result (fit : Fits C u s) (acc : B.Accurate u)
    (task : Mission L u a x y i j m)
    (old : m.1 = false → P.unresolved s.1 m.2)
    (d index : ℕ) (depth : B.level i = d) :
    P.Result x y a.size (P.rank u s) (fund C u s + (P.unit+13)*(d+1))
      (runFrom q H I d (i.val,j.val) m s a (d+1) index) := by
  induction d generalizing i j m a s index with
  | zero =>
    rw [Nat.mul_one]
    exact result_base fit acc task old depth 0 index
  | succ d ih =>
    have pos : 0 < B.level i := by omega
    have spec := P.inspect _ _ fit.service acc _ _ task.ready pos
    dsimp only [keys] at spec
    rw [depth,Nat.add_sub_cancel] at spec
    obtain ⟨valid,law,carry,new,spare,paid⟩ := spec
    let z := I.run (s.1,d,i.val,j.val)
    let t : Desk S := (z.1.1,s.2)
    have fit' : Fits C u t := ⟨fit.roster,valid,fit.same⟩
    have less : P.rank u t ≤ P.rank u s := Nat.add_le_add_left spare _
    have charge : z.2 + 13 + fund C u t ≤ fund C u s + (P.unit+13) :=
      P.result_probe (t := t) (s := s) paid
    by_cases halt : z.1.2.1.1 < 4
    · have change := P.prune fit' acc task.ready pos law halt
      rw [depth] at change
      rw [run_stop q H I _ _ _ _ _ _ _ (Nat.succ_pos d) halt]
      let r := react q (t,(d+1,i.val,j.val),z.1.2.1)
      change P.Result x y a.size _ _
        (((((d+1,i.val,j.val),false,none),r.1.1),a),z.2+r.2+9)
      rw [Nat.add_right_comm z.2 r.2 9]
      refine change.stopped a x y _ none _ less ?_
      rw [Nat.mul_succ]
      omega
    have go := Nat.le_of_not_gt halt
    obtain ⟨p,b,pair,lower,next⟩ := task.follow law go
    rw [depth,Nat.add_sub_cancel] at next
    have active := P.stale m s.1 t.1 z.1.2 carry new old go
    have later := ih fit' next active (index+1) (by omega)
    rw [Array.size_setIfInBounds] at later
    rw [run_go q H I _ _ _ _ _ _ _ (Nat.succ_pos d) go]
    rw [show d.succ - 1 = d by omega,pair]
    rw [pair] at later
    refine later.prepend less ?_
    rw [Nat.mul_succ (P.unit+13) (d+1)]
    unfold z at charge
    omega

end GMP.Panels.Short.Protocol
