import Rank2.Large.Order
import Rank2.Large.Survey
import Rank2.Large.InitialData

/-! One entire outer round, including reading the pencil and the current active mask. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Numbered I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}
  {J' : Type} [Fintype J'] [Online.Address J'] [DecidableEq J'] {T : Instance m I J' K}
  {E : Matrix a.F I K} {x y t' : Fin m → K}
  {N w H : ℕ} {k : Scheme N w H G}
  {V : Wire} {ξ : V K}


namespace Round
open Flow

def run (u : Resources d m r G R Z)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) :
    Flow (SearchInput d n p m) (Point m) Bool :=
  (InitialData.support d n p m).bind fun S =>
    (Survey.run u ((Fintype.card_fin n).le.trans hi) ((Fintype.card_fin p).le.trans hj) S).pre
      (InitialData.code u.full d n p S)

def peak (G : ℕ) (R Z : ℕ[X]) (d m r b : ℕ) :=
  InitialData.bound r G b + Survey.peak G R Z d m r (InitialData.bound r G b)

def decision (v₀ : Data n p m K) (s : Support m) (r : ℕ) (t t' : Fin m → K) : Bool → Prop
  | true => potential v₀ s r t + r^2432 ≤ potential v₀ s r t'
  | false => Stage.Close v₀ s t' (534*r^3184)

theorem run_ok (u : Resources d m r G R Z)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m)
    (ha : InputBound g b v₀) (ht : Stage.Bounded g b t) (hz : Stage.Alphabet g b z)
    (hb : 2 ≤ b) (s : Support m) :
    ∃ t' f, Stage.Bounded g b t' ∧ decision v₀ s r t t' f ∧
      Holds (run u hi hj) (height g) (z,v₀,s,t) t' f (23542*r^8768)
        (peak G R Z d m r b) := by
  have h₀ := InitialData.support_ok g z v₀ s t
  obtain ⟨e,P,hP,hD,h₁⟩ := InitialData.code_ok u ha ht hb z s hi hj
  have hb' : b ≤ InitialData.bound r G b := roof_mono _ _ _ _ (Nat.zero_le 12)
  obtain ⟨t',f,a,E,hA,hE,ht',hv,h₂⟩ := Survey.run_ok u (active s) hD ht hz
    ((Fintype.card_fin _).le.trans hi) ((Fintype.card_fin _).le.trans hj) (hb.trans hb') hb'
  have h₃ := h₀.bind (f := fun S =>
    (Survey.run u ((Fintype.card_fin n).le.trans hi) ((Fintype.card_fin p).le.trans hj) S).pre
      (InitialData.code u.full d n p S)) (h₂.pre h₁)
  have hw := Nat.pow_le_pow_right u.core.one (by decide : 7205 ≤ 8768)
  have hm := u.core.size.trans (Nat.pow_le_pow_right u.core.one (by decide : 3200 ≤ 8768))
  refine ⟨t',f,ht',?_,h₃.weaken (by omega) (by unfold peak;omega)⟩
  cases f with
  | true =>
    obtain ⟨y,hy,hG⟩ := hv
    exact improve u.core.large hP hA hE hG hy
  | false =>
    obtain ⟨h,h',rfl⟩ := hv
    exact close u.core.one u.core.size hP hA hE h h'

end Round
end Rank2.Large.Batch
