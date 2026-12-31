import Rank2.Forest.BuilderRun
import Rank2.Forest.Envelope
import Rank2.Forest.ThinSpeed
import Rank2.PolynomialCost

/-! The rectangular estimates supply every product used when appending
new rows. The original rows need not be pivot rows. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space
open Elim MM Code

variable {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
    {m b d w H n G : ℕ}

theorem ready_of_full (ht : Stripe.Full m b d w H)
    (h₀ : m ≤ w) (h₁ : b ≤ m) (h₂ : d ≤ b) (h₃ : m*b ≤ w)
    (hi : Fintype.card I ≤ b) (hj : Fintype.card J ≤ m) (hu : Fintype.card U ≤ d)
    {z : Solve U J} (hz : Gauss z w n G) :
    ∃ p : Builder I J U, Ready p m w H n G := by
  obtain ⟨i,hi'⟩ := ht.dmb U J I hu hj hi
  have hc (r : ℕ) : ∃ p : Product (Fin r) J U,
      r ≤ Fintype.card U → Valid p w H := by
    by_cases hr : r ≤ Fintype.card U
    · obtain ⟨p,hp⟩ := ht.dmb (Fin r) J U (by simpa using hr.trans hu) hj (hu.trans h₂)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨matrix fun _ _ => .lit false,fun he => (hr he).elim⟩
  have hf (r : ℕ) : ∃ p : Product I J (Fin r),
      r ≤ Fintype.card U → Valid p w H := by
    by_cases hr : r ≤ Fintype.card U
    · obtain ⟨p,hp⟩ := ht.bmd I J (Fin r) hi hj (by simpa using hr.trans hu)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨matrix fun _ _ => .lit false,fun he => (hr he).elim⟩
  choose c hc using hc
  choose f hf using hf
  have hr := hu.trans h₂
  have hm := hr.trans h₁
  exact ⟨⟨i,z,c,f⟩,hi.trans h₁,hj,hm,h₀,
    (Nat.mul_comm ..).le.trans ((Nat.mul_le_mul hj hi).trans h₃),
    (Nat.mul_comm ..).le.trans ((Nat.mul_le_mul hj hr).trans h₃),
    (Nat.mul_le_mul hm hi).trans h₃,(Nat.mul_le_mul hm hr).trans h₃,
    hi',hz,hc,hf⟩

theorem ready_height (C D : ℕ) :
    ∃ P : Polynomial ℕ, ∀ (m n h : ℕ), n ≤ m →
      Builder.extendH m (C*m) (8*n) (D*(8*n)) h ≤ P.eval (m+h) := by
  let A := {i : ℕ × ℕ × ℕ // i.2.1 ≤ i.1}
  let L := fun i : A => i.val.1 + i.val.2.2
  have hm : Poly L (fun i : A => i.val.1) := Poly.basic (fun _ => Nat.le_add_right ..)
  have hh : Poly L (fun i : A => i.val.2.2) := Poly.basic (fun _ => Nat.le_add_left ..)
  have hn : Poly L (fun i : A => i.val.2.1) := hm.mono (fun i => i.property)
  have ht := (Poly.const _ 8).mul hn
  have hc := (Poly.const _ C).mul hm
  have hd := (Poly.const _ D).mul ht
  have ha := (hh.add (hm.product hc hh hh)).add (Poly.const _ 3)
  have hu := hm.product hc (hm.inverse ha) ha
  have hb := (ha.add (hm.product hc ha hu)).add (Poly.const _ 3)
  obtain ⟨P,hP⟩ := (ha.add (ht.gauss ha hd)).add hb
  exact ⟨P,fun m n h he => hP ⟨(m,n,h),he⟩⟩

end Rank2.Forest.Space
