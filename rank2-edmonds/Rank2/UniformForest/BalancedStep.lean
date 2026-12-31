import Rank2.UniformForest.BalancedJoin
import Rank2.OnlineLocal.Forest

set_option autoImplicit false
namespace Rank2.UniformForest.Balanced
open Forest Forest.Vault Online

variable {I R : Type} {L G : I → Type} {V : I → Wire}
    {A : Wire} {l : List I} {view : R → I} {γ : ∀ i, G i → L i}
    {f : ∀ i, Flow A (fun _ : L i => V i)}
    {c b n h : ℕ}

def cost (b h : ℕ) := 2^h*(b+48)-16

theorem next (b h : ℕ) : cost b h + cost b h + 16 ≤ cost b (h+1) := by
  have hs : 48 ≤ 2^h*(b+48) := (Nat.le_add_left ..).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  unfold cost
  rw [pow_succ,mul_comm (2^h) 2,mul_assoc]
  omega

@[macro_inline] def send {v : Vault L V l} {e : l.length ≤ 2^h}
    (z : Box view γ l) (hz : z.embed A V h e = v) :
    FF' (Flow.send (A:=v.wire) (V:=fun v : Vault L V l => v.wire) v .arg)
      (Box.embed (view:=view) (γ:=γ) A V h e) c 2 := by
  subst v
  exact FF'.send z EC.arg

@[macro_inline] def empty (A : Wire) (V : I → Wire) (view : R → I)
    (γ : ∀ i, G i → L i) (f : ∀ i, Flow A (fun _ : L i => V i)) (c b : ℕ) :
    FF' (Flow.tower f 0 []) (Box.embed (view:=view) (γ:=γ) A V 0 (by simp)) c (cost b 0) := by
  rw [Flow.tower,Flow.vault]
  exact (send (Box.blank view γ) (Box.blank_eq view γ A V)).pad
    (by simp [cost])

@[macro_inline] def single (r : R)
    (e : FF' (f (view r)) (γ (view r)) c b) :
    FF' (Flow.tower f 0 [view r])
      (Box.embed (view:=view) (γ:=γ) A V 0 (by simp)) c (cost b 0) := by
  rw [Flow.tower,Flow.vault,Flow.vault]
  refine (e.retain.bind (b':=(1+(1+2+1)+2)+2+1) ?_).pad
    (by simp [cost];omega)
  intro x
  refine ((FF'.after EC.fst
    (send (c:=c) (Box.blank view γ) (Box.blank_eq view γ A V))).save EC.snd).bind (b':=2) ?_
  intro s
  have he : s.embed A V 0 (by simp) = Vault.blank L V A := by
    unfold Box.embed Vault.blank
    congr 1
    funext i hi
    exact (List.not_mem_nil hi).elim
  exact send (Box.unit view γ _ x) ((Box.unit_eq view γ A V _ x).trans
    (congrArg (fun v => v.push (γ (view r) x)) he.symm))

@[macro_inline] def bottom (s : Slice view l) (hh : l.length ≤ 2^0)
    (e : ∀ r, FF' (f (view r)) (γ (view r)) c b) :
    FF' (Flow.tower f 0 l) (Box.embed (view:=view) (γ:=γ) A V 0 hh) c (cost b 0) := by
  let P := fun l : List I => ∀ hh : l.length ≤ 2^0,
    FF' (Flow.tower f 0 l) (Box.embed (view:=view) (γ:=γ) A V 0 hh) c (cost b 0)
  have hz := s.length
  by_cases hs : s.size = 0
  · have hl : l=[] := List.length_eq_zero_iff.mp (hz.symm.trans hs)
    exact Eq.mp (congrArg P hl.symm) (fun _ => empty A V view γ f c b) hh
  have ht : s.size=1 := by change l.length ≤ 1 at hh;omega
  exact Eq.mp (congrArg P (s.one ht).symm)
    (fun _ => single (s.head ht) (e _)) hh

end Rank2.UniformForest.Balanced
