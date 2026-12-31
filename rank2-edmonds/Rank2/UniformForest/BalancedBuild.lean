import Rank2.UniformForest.BalancedStep
import Rank2.Online.Descend
import Rank2.OnlineLocal.Predict

set_option autoImplicit false
namespace Rank2.UniformForest.Balanced
open Forest Forest.Vault Online

variable {I R : Type} {L G : I → Type} {V : I → Wire}
    {A : Wire} {l : List I} {view : R → I} {γ : ∀ i, G i → L i}
    {f : ∀ i, Flow A (fun _ : L i => V i)}
    {c b n h : ℕ}


@[macro_inline] def merge (s : Slice view l) (e : l.length ≤ 2^(h+1))
    (x : FF' (Flow.tower f h (earlier l))
      (Box.embed (view:=view) (γ:=γ) A V h (bound₁ e)) c (cost b h))
    (y : FF' (Flow.tower f h (later l))
      (Box.embed (view:=view) (γ:=γ) A V h (bound₂ e)) c (cost b h)) :
    FF' (Flow.tower f (h+1) l)
      (Box.embed (view:=view) (γ:=γ) A V (h+1) e) c (cost b (h+1)) := by
  rw [Flow.tower]
  refine (x.retain.bind (b':=(1+(1+cost b h+1)+2)+2+1) ?_).pad
    (by have := next b h;omega)
  intro u
  refine ((FF'.after EC.fst y).save EC.snd).bind (b':=2) ?_
  exact fun v => send (Box.join s u v) (Box.join_eq s u v A V h e)

@[macro_inline] def tower (h : ℕ) (s : Slice view l) (hh : l.length ≤ 2^h)
    (e : ∀ r, FF' (f (view r)) (γ (view r)) c b) :
    FF' (Flow.tower f h l) (Box.embed (view:=view) (γ:=γ) A V h hh) c (cost b h) :=
  Guard.call (P:=fun l => Slice view l → ∀ hh : l.length ≤ 2^h,
    FF' (Flow.tower f h l) (Box.embed (view:=view) (γ:=γ) A V h hh) c (cost b h))
    (descend (P:=fun t => ∀ g : Guard (List I), Slice view g.spec → ∀ hz : g.spec.length ≤ 2^t,
      FF' (Flow.tower f t g.spec) (Box.embed (view:=view) (γ:=γ) A V t hz) c (cost b t))
      (fun _ _ s hz => bottom s hz e)
      (fun t ih g s hz =>
        let recur := fun (l : Guard (List I)) => ih () l
        merge s hz
          (Guard.call (P:=fun l => Slice view l → ∀ hh : l.length ≤ 2^t,
            FF' (Flow.tower f t l) (Box.embed (view:=view) (γ:=γ) A V t hh) c (cost b t))
            recur (earlier g.spec) s.front (bound₁ hz))
          (Guard.call (P:=fun l => Slice view l → ∀ hh : l.length ≤ 2^t,
            FF' (Flow.tower f t l) (Box.embed (view:=view) (γ:=γ) A V t hh) c (cost b t))
            recur (later g.spec) s.back (bound₂ hz))) h) l s hh

open OnlineLocal

def fee (b n : ℕ) := 2*(1+n)*(b+512)

theorem fee_ok (h : l.length ≤ n) :
    cost b (levels l.length)+price (l.length+1)+1 ≤ fee b n := by
  have he : 2^(levels l.length)*(b+48) ≤ 2*(1+n)*(b+48) :=
    Nat.mul_le_mul_right _ ((levels_upper l.length).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left h 1)))
  have hp : Sparse.levels (l.length+1) ≤ n+3 := by
    unfold Sparse.levels
    exact (Nat.succ_le_succ (Nat.log_le_self ..)).trans (by omega)
  unfold cost fee price
  rw [Nat.mul_add _ b 512,Nat.mul_assoc 2 _ 512]
  rw [Nat.mul_add (2*(1+n)) b 48,Nat.mul_assoc 2 _ 48] at he
  omega


@[macro_inline] def build (d : Layout view l) (hn : l.length ≤ n)
    (e : ∀ r, FF' (f (view r)) (γ (view r)) c b) :
    FF' (Flow.balanced f l) (Box.value (view:=view) (γ:=γ) A V) c (fee b n) := by
  let s := Slice.full d
  let t := Layers.binary (s.size+1)
  have hs : t.val+1 = levels l.length := by
    rw [levels,Rank2.width,Nat.add_comm 1 l.length,←s.length]
    exact congrArg (·+1) (Layers.binary_ok _).1
  let P := fun h => ∀ hh : l.length ≤ 2^h,
    FF' (Flow.tower f h l) (Box.embed (view:=view) (γ:=γ) A V h hh) c (cost b h)
  have hv := Eq.mp (congrArg P hs)
    (fun e₀ => tower (t.val+1) s e₀ e) (levels_bound _)
  exact (FF'.charge t (Layers.binary_ok _).2 hv).pad (by rw [s.length];exact fee_ok hn)
end Rank2.UniformForest.Balanced
