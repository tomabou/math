import GMP.Near.Digits.Window

/-!
# The unique crossing depth along an ancestor chain
-/

namespace GMP.Near.Digits

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route GMP.Near.Jump

def Strip (x : Frame) (u v i : ℕ) := ownsAt x.s x.a u i ∧ ¬ownsAt x.s x.a v i

def Crosses (x : Frame) (v i b : ℕ) :=
  ∀ w, Live x.a w → Above x.s x.a w v → (ownsAt x.s x.a w i ↔ x.dep w < b)

variable {x : Frame} {R K k u v w i j b : ℕ}

theorem crossing (a : Route.Ready x R K) (hv : Live x.a v) (hu : Live x.a u)
    (anc : Above x.s x.a u v) (target : Strip x u v i) :
    ∃ b, (x.dep u < b ∧ b ≤ x.dep v) ∧ Crosses x v i b := by
  classical
  let P := fun n => ∃ w, Live x.a w ∧ Above x.s x.a w v ∧ x.dep w = n ∧ ¬ ownsAt x.s x.a w i
  have last : P (x.dep v) := ⟨v,hv,Above.refl ..,rfl,target.2⟩
  have some : ∃ n, P n := ⟨x.dep v,last⟩
  let b := Nat.find some
  obtain ⟨z,hz,above,level,absent⟩ := Nat.find_spec some
  have cut (w) (live : Live x.a w) (up : Above x.s x.a w v) :
      ownsAt x.s x.a w i ↔ x.dep w < b := by
    constructor
    · intro own
      by_contra! le
      exact absent ((line a hv hz live above up (level.trans_le le)).owns own)
    intro lt
    by_contra no
    have early : P (x.dep w) := ⟨w,live,up,rfl,no⟩
    exact lt.not_ge (Nat.find_min' some early)
  exact ⟨b,⟨(cut u hu anc).mp target.1,Nat.find_min' some last⟩,cut⟩

theorem slice (a : Route.Ready x R K) (fit : x.H ≤ x.D^36) (hv : Live x.a v)
    (hk : k ≤ 36) (w : Token) (nonempty : w.1 < w.2) (inRange : w.2 ≤ x.dep v)
    (aligned : x.D^k ∣ w.2) (eq : (w.2-w.1)/x.D^k*x.D^k = w.2-w.1)
    (high : (w.2-w.1)/x.D^k ≤ x.D) :
    let y := seek (x,v,w.2)
    let d := (w.2-w.1)/x.D^k
    Band x y k d ∧ AtDepth x.s x.a x.z v w.2 y ∧
      AtDepth x.s x.a x.z v w.1 (x.ancestor y k d) := by
  let y := seek (x,v,w.2)
  let d := (w.2-w.1)/x.D^k
  have endp := seek_spec a fit hv inRange
  have level : x.dep y = w.2 := endp.level
  have low : 0 < d := by
    by_contra! le
    have zero : (w.2-w.1)/x.D^k = 0 := Nat.eq_zero_of_le_zero le
    rw [zero,Nat.zero_mul] at eq
    omega
  have len : d*x.D^k = w.2-w.1 := eq
  have run : Band x y k d := by
    refine ⟨endp.live,hk,low,high,?_,by omega⟩
    rw [Frame.aligned,Frame.rest,level]
    exact Nat.mod_eq_zero_of_dvd aligned
  have past := endp.trans (run.endpoint a)
  rw [level,len,Nat.sub_sub_self nonempty.le] at past
  exact ⟨run,endp,past⟩

end GMP.Near.Digits
