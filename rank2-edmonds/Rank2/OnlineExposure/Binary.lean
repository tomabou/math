import Rank2.OnlineExposure.Route

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


namespace Route
open Audit.Dispatch

def bin (p : Code A Index) (f : ℕ → Code A B) (b : ℕ) : ℕ → Code A B
  | 0 => f b
  | d+1 =>
    .cond (.le (.number (b+2^d)) p) (bin p f (b+2^d) d) (bin p f b d)

theorem bin_ok [Field K] [DecidableEq K] (h : K → ℕ) (x : A K) (p : Code A Index)
    (f : ℕ → Code A B) (hp : p.run h x = .step n w) (hb : b ≤ n)
    (hd : n < b+2^d) :
    (bin p f b d).run h x = costed (d*(w+3)) ((f n).run h x) := by
  induction d generalizing b with
  | zero =>
    rw [bin,Nat.zero_mul,costed_zero]
    simp only [pow_zero] at hd
    rw [show b=n by omega]
  | succ d ih =>
    rw [bin]
    let t := decide (b+2^d ≤ n)
    have he : (Code.le (.number (b+2^d)) p).run h x = .step t (w+2) := by
      simp [t,Code.run,hp,Run.bind,Run.step];omega
    refine (bit.ok h x _ (fun z => if z then bin p f (b+2^d) d else bin p f b d) he).trans ?_
    change costed (w+2+1) ((if t then bin p f (b+2^d) d else bin p f b d).run h x) = _
    rw [pow_succ] at hd
    by_cases ht : b+2^d ≤ n
    · rw [ite_eq_left (show t = true from decide_eq_true ht),ih ht (by omega),costed_add]
      rw [Nat.succ_mul]; congr 1;omega
    · rw [ite_eq_right (show ¬t = true from fun e => ht (of_decide_eq_true e)),ih hb (by omega),costed_add]
      rw [Nat.succ_mul];congr 1;omega

def position (o : Fin m) (d : ℕ) (hd : m ≤ 2^d) : Route (AddrV m) (Fin m) where
  fee w := d*(w+4)
  value y := y
  code p f := bin (.toNat p) (fun n => f (clamp o n)) 0 d
  ok := by
    intro K _ _ A B h x p f y w hp
    change Fin m at y
    have ht : (Code.toNat p).run h x = Run.step y.val (w+1) := by
      simp [Code.run,hp,Run.bind,Run.step]
    rw [bin_ok h x _ _ ht (Nat.zero_le _) (by rw [zero_add];exact y.isLt.trans_le hd)]
    simp [clamp,y.isLt,Nat.add_assoc]

end Route

def Reader.position (o : Fin m) (d : ℕ) (hd : m ≤ 2^d) (hn : 0 < d) :
    Reader (Route.position o d hd) where
  get x := Run.step x 8
  ok := by
    intro K N x y h
    refine ⟨h.addr,rfl,?_⟩
    apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < d*(0+4) by positivity))
    exact le_trans (show 8+128 ≤ 16384 by decide) (rate_large N)

end Rank2.OnlineExposure
