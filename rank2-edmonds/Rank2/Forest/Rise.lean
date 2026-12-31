import Rank2.Forest.Descend
import Rank2.Forest.LeafBatch

/-!
# Recombining the two children
Both endpoints returned by recursive calls are aligned with the
original left endpoint. Thus the same strips suffice for one upward
merge. The two child supports need not be disjoint.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Internal Circuit Duo Component Run Code

variable {A : Wire} {m d h n w v : ℕ} {I J T K : Type}
    [Fintype I] [Online.Address I] [Fintype J] [Field K] [DecidableEq K] {g : Gauge K}
    {P Q R S : Palette m J T K} {c : J} {N : Node m I}
    {x y u t : Fin m → K} {L : Capacity} {E : Engine d m J}
    {q : Desk A m J T (count N.area)} {f : I → Bool}
    {a : A K} {Z : Code A (Point d)} {z : Fin d → K}
    {left : Reply A m {i // f i = true}} {right : Reply A m {i // ¬f i = true}}

def rise (E : Engine d m J) (Z : Code A (Point d)) (N : Node m I) (c : J)
    (q : Desk A m J T (count N.area)) (f : I → Bool)
    (left : Reply A m {i // f i = true}) (right : Reply A m {i // ¬f i = true}) : Reply A m I :=
  left.retain.bind fun l =>
    ((Flow.after .fst right).retain).bind fun r =>
      Flow.send (recombine f l r)
        (Desk.blend E (.seq .fst (.seq .fst Z)) N.area (1024*N.mass)
          ((q.pull .fst).pull .fst) (ruleList c l) (ruleList c r)
          (.seq .fst .snd) .snd)

def riseW (L : Capacity) (N : Node m I) := blendW L (count N.area) (1024*N.mass)

theorem rise_ok (hE : Rated E L) (hz : Alphabet g L Z a z)
    (hp : Loaded g L (n+1) q a P x (points N.area))
    (hm : Midway N g h c P x Q y R u S t)
    (hs : count N.area ≤ L.size) (hu : 1024*N.mass ≤ L.length)
    (hl : Arrives g left a (Answer (N.left f) g L c P x) w L.peak)
    (hr : Arrives g right a (Answer (N.right f) g L c R u) v L.peak) :
    Arrives g (rise E Z N c q f left right) a (Answer N g L c P x)
      (w+(v+riseW L N)) L.peak := by
  unfold rise
  refine (hl.retain.bind (v := v+riseW L N) (b := L.peak) ?_).weaken le_rfl (by omega)
  rintro l ⟨a',b⟩ ⟨(ha : a' = a),hb⟩
  subst a'
  have ht : Meets ((Code.fst (A := A) (B := Point m)).run (height g) (a,b)) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  refine ((Arrives.after ht hr).retain.bind (v := riseW L N) (b := L.peak) ?_).weaken
    (by omega) (by omega)
  rintro r ⟨ab,k⟩ ⟨(ha : ab = (a,b)),hk⟩
  subst ab
  have h₁ := hb.offer.mono (N.left_in f)
  have h₂ := (hk.offer.mono (N.right_in f)).rebase hm.first (hm.low.mono N.lower_in)
  have hq := (hp.before (D := Point m) b).before (D := Point m) k
  have hz' := (hz.before (D := Point m) b).before (D := Point m) k
  have h₃ : Cost g (.seq .fst .snd) ((a,b),k) b 0 L.height :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,fun i => (h₁.bounded i).trans hE.point_le⟩
  have h₄ : Cost g (.snd : Code (Both (Both A (Point m)) (Point m)) _) ((a,b),k) k 0 L.height :=
    Cost.snd _ (fun i => (h₂.bounded i).trans hE.point_le)
  have ha := sizes f
  have hi := N.width
  have hv : count N.area ≤ 1024*N.mass := by omega
  have hw : weight (ruleList (T := T) c l) ≤ 1024*N.mass :=
    (rules_weight ..).trans (by unfold Node.mass; omega)
  have hw' : weight (ruleList (T := T) c r) ≤ 1024*N.mass :=
    (rules_weight ..).trans (by unfold Node.mass; omega)
  obtain ⟨j,hj,ho,_⟩ := hq.blend hE hz' hs hv hu hw hw' h₁ h₂ h₃ h₄
  exact Arrives.send hj (answer_both hb.correct hk.correct ho)

end Rank2.Forest.Secant
