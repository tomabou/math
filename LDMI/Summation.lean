import LDMI.MaskOps

/-! Sums, cardinalities and the fixed enumeration rank. These loops
use one scalar accumulator, or an index and a found bit. -/
open Finset
namespace LDMI
variable {K W Γ A V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} {a b i j : ℕ} [DecidableEq V]

private theorem fold_sum [AddCommMonoid A] (l : List V) (p : l.Nodup)
    (f : V → A) (r : A) : l.foldl (fun s z => s + f z) r = r + ∑ z ∈ l.toFinset, f z := by
  induction l generalizing r with
  | nil => simp
  | cons z l ih =>
    obtain ⟨hz,nd⟩ := List.nodup_cons.mp p
    rw [List.foldl_cons,ih nd,List.toFinset_cons,sum_insert (by simpa),add_assoc]

private theorem fold_idx (l : List V) (x : V) (r : ℕ) (b : Bool) :
    (l.foldl (fun (s : ℕ × Bool) z =>
      if s.2 then s else if z = x then (s.1,true) else (s.1+1,false)) (r,b)).1 =
      if b then r else r + l.idxOf x := by
  induction l generalizing r b with
  | nil => simp
  | cons z l ih =>
    rw [List.foldl_cons,List.idxOf_cons]
    have h : (z == x) = decide (z = x) := Bool.eq_iff_iff.mpr (by simp)
    rw [h]
    cases b <;> by_cases e : z = x <;> simp [ih,e]; omega

namespace Prog

def idxOf {f : Γ → V} (p : Prog m a i f) (v : Range m V) :
    Prog m (max a 1) (i+180) (fun x => v.sweep.seq.idxOf (f x)) := by
  let e := arg m (V × (ℕ × Bool) × V)
  let s := e.snd.fst
  let body := s.snd.cond s ((e.snd.snd.eqI v e.fst).ite
    (s.fst.pair (lit m _ true)) (s.fst.inc.pair (lit m _ false)))
  let z := ((izero m V).pair (lit m V false)).scan body v
    ((SpaceOf.index m).pair (.bit m))
  refine ((p.seq z.fst).fit _ _ (by omega) (by omega)).congr (fun x => ?_)
  simpa only [Bool.false_eq_true,if_false,zero_add] using fold_idx v.axis.indices (f x) 0 false

variable [Fintype V]

def sumAll {f : Γ × V → W} (p : Prog m a i f) (v : Range m V) :
    Prog m (a+1) (i+80) (fun x => ∑ z, f (x,z)) := by
  let e := arg m (Γ × W × V)
  let body := e.snd.fst.plus ((e.fst.pair e.snd.snd).seq p)
  let z := (nil m Γ).scan body v (.weight m) (by omega)
  refine (z.fit _ _ (by omega) (by omega)).congr (fun x => ?_)
  simpa only [v.axis.complete,zero_add] using
    fold_sum v.axis.indices v.axis.nodup (fun l => f (x,l)) 0

def sumOn {f : Γ × V → W} {S : Γ → Finset V} (p : Prog m a i f) (v : Range m V)
    (q : Prog m b j S) :
    Prog m (max a b + 1) (i+j+140) (fun x => ∑ z ∈ S x, f (x,z)) := by
  let body := ((last m Γ V).mem v (q.up V)).ite p (nil m (Γ × V))
  refine ((body.sumAll v).fit _ _ (by omega) (by omega)).congr (fun x => ?_)
  simpa only [univ_inter] using sum_ite_mem univ (S x) (fun z => f (x,z))

def card {S : Γ → Finset V} (p : Prog m a i S) (v : Range m V) :
    Prog m (max a 1) (i+140) (fun x => (S x).card) := by
  let e := arg m (Finset V × ℕ × V)
  let body := (e.snd.snd.mem v e.fst).ite e.snd.fst.inc e.snd.fst
  let z := (izero m (Finset V)).scan body v (.index m)
  refine ((p.seq z).fit _ _ (by omega) (by omega)).congr (fun x => ?_)
  have h := fold_sum v.axis.indices v.axis.nodup (fun l => if l ∈ S x then 1 else (0 : ℕ)) 0
  simp only [v.axis.complete,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,zero_add] at h
  have e (s : ℕ) (z : V) : s + (if z ∈ S x then 1 else 0) = (if z ∈ S x then s + 1 else s) := by
    split <;> simp
  simpa only [e] using h

end Prog
end LDMI
