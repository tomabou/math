import Rank2.Jet.Row

/-! Bound a step by a common denominator for each of the input
arrays. None of the denominators enter the program. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

namespace Sweep
open Finset
open scoped Classical
variable {σ : Equiv.Perm (Line m)} {u₀ : Cover m}

open Internal Code Large Large.Flow
variable {θ : Line m → Bool} {b₁ b₂ b₃ : ℕ} {t₁ t₂ t₃ : K} {W : Wire}

variable [DecidableEq K] {u₀' : Dom S → K} 


theorem term_ok (r e : Dom S) (hu : Fits g t₁ b₁ (u₀' r))
    (hx : Fits g t₂ b₂ (x r.val.1)) (hb : Fits g t₃ b₃ (B r.val e.val)) (a : T → K) :
    Computes g (term S e r) ((B,x,a),u₀') (u₀' r*x r.val.1*B r.val e.val)
      10 (t₁*t₂*t₃) (b₁+b₂+b₃) := by
  let v : Buf S K := ((B,x,a),u₀')
  have h₁ : Computes g (.atIdx .snd r) v (u₀' r) 2 t₁ b₁ :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hu⟩
  have h₂ : Computes g (.atIdx (.seq .fst (.seq .snd .fst)) r.val.1) v (x r.val.1) 2 t₂ b₂ :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hx⟩
  have h₃ : Computes g (.get (.seq .fst .fst) r.val e.val) v (B r.val e.val) 4 t₃ b₃ :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hb⟩
  exact (h₁.mul h₂).mul h₃

def advanceH (q b h : ℕ) := b+h*q+h*(q*q)+q

theorem move_ok (hx : Within S x) (hz : Stage.Bounded g h x) (hb : Small g h B)
    (hu : Smooth g (now S (jet B x a n)) b₁) (u : T → K) :
    Meets ((move S).run (height g) ((B,x,u),now S (jet B x a n)))
      ((B,x,u),now S (jet B x a (n+1))) (rowW (loss S)) (advanceH (loss S) b₁ h+2) ∧
    Smooth g (now S (jet B x a (n+1))) (advanceH (loss S) b₁ h) := by
  obtain ⟨t₁,h₁,h₁',hv⟩ := hu.exists_den
  obtain ⟨t₂,h₂,h₂',hx'⟩ := Fits.common (fun r : Dom S => hz r.val.1)
  obtain ⟨t₃,h₃,h₃',hb'⟩ := Fits.common (fun r : Dom S × Dom S => hb r.1.val r.2.val)
  rw [Fintype.card_prod] at hb' h₃'
  let q := loss S
  let b := b₁+h*q+h*(q*q)
  have ht : ValidScale g b (t₁*t₂*t₃) := (h₁'.mul h₂').mul h₃'
  have hp : t₁*t₂*t₃ ≠ 0 := mul_ne_zero (mul_ne_zero h₁ h₂) h₃
  have he (e : Dom S) : Computes g (.fixedSum (term S e)) ((B,x,u),now S (jet B x a n))
      (now S (jet B x a (n+1)) e) (11*q+1) (t₁*t₂*t₃) (b+q) := by
    rw [now,next_at hx]
    have he := sumList_computes (Online.ordered Finset.univ) hp ht (fun r => term_ok (u₀':=now S (jet B x a n)) r e
      (hv r) (hx' r) (hb' (r,e)) u)
    rw [OnlineLocal.sum_ordered,Online.length_ordered,Finset.card_univ] at he
    exact he
  have hf : Meets ((.fst : Code (Buf S) (Base m)).run (height g)
      ((B,x,u),now S (jet B x a n))) (B,x,u) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨(pair_meets hf (Code.tab_meets (fun e => (he e).1))).weaken
    (Nat.zero_add _).le (Nat.zero_max _).le,⟨_,hp,ht.mono (Nat.le_add_right b q),fun i => (he i).2⟩⟩

end Sweep
end Rank2.Local
