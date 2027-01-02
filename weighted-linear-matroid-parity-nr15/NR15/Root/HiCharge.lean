import NR15.Root.HiPass
import NR15.Root.HiSettle

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Search
open NR15.Run
variable {X F : Type} [Field F] [DecidableEq F] {G : Graph X}
  {x : X} {s : State}

def hop (G : Graph X) : Row (X × State) (X × State) := fun p q t =>
  ∃ s, G.OK p.1 ∧ p.2 = encode G p.1 s ∧ 0 < top G p.1 s ∧
    q = (p.1,encode G p.1 (pass G p.1 s)) ∧ t = priceOf G p.1 (head G p.1 s)

def active (p : X × State) : Bool := decide (0 < p.2.2 1)

theorem on {p q : X × State} {t : ℝ} (h : hop G p q t) : active p = true ∧ 1 ≤ t := by
  obtain ⟨s,_,e,w,_,rfl⟩ := h
  unfold active
  rw [e,decide_eq_true_eq]
  exact ⟨w,(width_pos ..).trans (fee_width ..)⟩

theorem Graph.Fast.bill (f : G.Fast F) : Bill F (hop G) := by
  apply Bill.uniform
  intro I a b T h
  choose s ok enc pos out time using h
  have bud : Budget T := by intro i;rw [time];exact (width_pos ..).trans (fee_width ..)
  have p := Fixed.var (F:=F) (X:=X × State)
  have win := Tournament.paid_winner bud ((p.fst.seq f.size).paid a bud)
    (p.snd.snd.paid a bud) (by intro i;rw [time];exact fee_width ..)
  have e : Paid F a (fun i => head G (a i).1 (s i)) T :=
    win.congr (by intro i;rw [enc];rfl)
  have y := ((((p.fst.paid a bud).pair e).pair
    ((p.snd.paid a bud).congr enc)))
  have v := f.pay_run (s:=s) ok (fun i => (maximum (pos i)).1)
  rw [show (fun i => (priceOf G (a i).1 (head G (a i).1 (s i)):ℝ)) = T from
    funext fun i => (time i).symm] at v
  exact ((p.fst.paid a bud).pair (y.seq v)).congr fun i => (out i).symm

def pending (G : Graph X) (x : X) (v : ℕ → ℕ) (s : State) :=
  ∑ i ∈ range (G.n x), if done s i then 0 else v i

theorem Ready.drop (r : Ready G x s) (ok : G.OK x) (w : 0 < top G x s) (v : ℕ → ℕ) :
    pending G x v (Search.pass G x s) + v (head G x s) = pending G x v s := by
  let u := head G x s
  have d : ¬done s u := fun h => w.ne' ((maximum w).2.symm.trans h.1)
  have eq : ∑ i ∈ range (G.n x), (if i = u then v i else 0) = v u := by
    simp [(maximum w).1,u]
  unfold pending
  rw [←show _ = v (head G x s) from eq,←Finset.sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [(r.pass ok w).2]
  by_cases z : i = u
  · subst i;simp [d,u] at *
  simp [show i ≠ head G x s from z,z]

theorem Ready.finish {s : State} (r : Ready G x s) (ok : G.OK x) :
    ∃ y k c, Walk (hop G) (x,encode G x s) (x,encode G x y) c k ∧ top G x y = 0 ∧
      k ≤ pending G x (fun _ => 1) s ∧
      c ≤ pending G x (fun i => G.deg x i+1) s * (width G x : ℝ) ∧ Ready G x y := by
  by_cases w : top G x s = 0
  · exact ⟨s,0,0,.nil _,w,Nat.zero_le _,by positivity,r⟩
  have z := Nat.pos_of_ne_zero w
  have e := r.drop ok z (fun _ => 1)
  have l := r.drop ok z (fun i => G.deg x i + 1)
  obtain ⟨y,k,c,a,b,u,v,d⟩ := (r.pass ok z).1.finish ok
  refine ⟨y,k+1,priceOf G x (head G x s)+c,.cons ⟨s,ok,rfl,z,rfl,rfl⟩ a,b,by omega,?_,d⟩
  rw [←l,priceOf]
  push_cast
  linarith only [v]
termination_by pending G x (fun _ => 1) s
decreasing_by omega

end Search
end NR15.Root.High
