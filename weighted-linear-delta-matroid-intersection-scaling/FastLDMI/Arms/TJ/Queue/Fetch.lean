import FastLDMI.Arms.TJ.Queue.Price

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

variable {W : List (Label (Idx A I) K)} {Y : Label (Idx A I) K}
    {U : Finset (Idx A I)} {φ : Idx A I → Idx A I} {n : ℕ}
    {ρ : I → K} {o : Order (Idx A I)} {omitAt : ℕ → Bool}

variable {F : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

variable [DecidableEq K]

theorem recover_le {n b l d u t a : ℕ}
    (y : n ≤ 600*(a+d+1)*240)
    (z : b ≤ 600*(a+d+1)*240*(2*l+1+u))
    (w : l ≤ 28*d) (g : u ≤ t+1) (j : t ≤ d) :
    n+b ≤ Many.bill 9000000 d a := by
  have h := z.trans (show 600*(a+d+1)*240*(2*l+1+u) ≤
      600*(a+d+1)*240*(2*(28*d)+1+(d+1)) by gcongr;omega)
  unfold Many.bill
  ring_nf at h y ⊢
  omega

theorem Table.recover (p : Table h B s l C v z L J T π H W F)
    (d : Axis V) (y : Names π J H z W F pick)
    (o : Order (Idx A I)) (i : Fin W.length) :
    ∃ n a j t, Recover o (feed π J H) (W.get i) (bundle a t) n ∧
      n ≤ Many.bill 9000000 (Fintype.card I) (Fintype.card A) ∧
      pick i = π a ∧ (W.get i).1.2 = Lane.pos j ∧
      F.pick i = TF.decode z t j ∧ ∃ D, Virtual B v L (insert j t) D := by
  obtain ⟨S,c,q,b,a,u,w⟩ := y i
  obtain ⟨r,e⟩ := p.usable d i
  obtain ⟨a',j,m,l,g,h,k⟩ := p.wins d e q
  have f := src_bundle.mp (m ▸ u)
  subst a'
  obtain ⟨n,v⟩ := q.run o
  have z' := (v.spec p.plan.upper_zero).2
  rw [mul_zero,add_zero] at z'
  have s := p.report.stack _ (List.get_mem _ i)
  have t := (local_le (K:=K) o [.read,.read,.empty,.jump] (by simp))
  simp only [fee,Dag.rate,Axis.length_eq,card] at t z'
  have k' := k.trans_eq (congrArg Finset.card m)
  rw [card_bundle] at k'
  refine ⟨_,a,j,pull S,?_,recover_le t z' s k' (card_le_univ _),w,l,?_,h⟩
  · rw [← m]
    exact .start v
  rw [b,l,m,extra_decode,pull_bundle]

end Queue

end
end FastLDMI.Arms.TJ
