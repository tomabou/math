import FastLDMI.Arms.TJ.Queue.Pass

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

theorem price {d l c p q r x : ℕ} (w : r ≤ 28*d) (y : x ≤ d)
    (u : c ≤ 100*(d+1)*(d+1+l))
    (v : p ≤ 600*(l+d+1)*240*(2*r+x+1))
    (b : q ≤ 300100*(l+d+1)*(r+x+1)+30*(r+1)^2) :
    c+p+q ≤ Many.bill 20000000 d l := by
  have v' := v.trans (show 600*(l+d+1)*240*(2*r+x+1) ≤
    600*(l+d+1)*240*(2*(28*d)+d+1) by gcongr)
  have b' := b.trans (show 300100*(l+d+1)*(r+x+1)+30*(r+1)^2 ≤
    300100*(l+d+1)*(28*d+d+1)+30*(28*d+1)^2 by gcongr)
  unfold Many.bill
  ring_nf at u v' b' ⊢
  omega

theorem Generate.sound [DecidableEq K]
    (g : Generate o π J H a₀ T a W omitAt n)
    (p : Program h B s l C v z L J T π H)
    (e : ∀ b, a₀ ≤ b) :
    Report π J H T W ∧ Shield.Chosen (Lane.push A a) W omitAt ∧
    n ≤ Many.bill 20000000 (Fintype.card I) (Fintype.card A) := by
  cases g with
  | run u t =>
    rw [flash_eq] at u t
    have w := p.paint e 0
    rw [wide_zero] at w
    obtain ⟨rfl,m,f⟩ := t.spec w u.read
    refine ⟨p.report e u.read,m,?_⟩
    have b := u.bound
    simp only [fee,Dag.rate,Axis.length_eq,card,Lane.tags,List.length_map] at b
    simp only [Shield.postTime,card,Lane.tags,List.length_map] at f
    exact price (p.count e u.read).2 p.scheme.order.small (init_le p.scheme.order.small) b f

end Queue

end
end FastLDMI.Arms.TJ
