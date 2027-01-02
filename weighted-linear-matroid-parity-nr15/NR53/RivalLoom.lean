import NR53.RivalRoot
import NR53.RivalFinish

/-! A nearby challenger can be compared by singleton counts alone. No
assumption on how ties are broken inside a selector block is required. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Rack
open Finset Matrix Ordinary Skew Fan
variable {F I : Type} [Field F]

namespace Loom
variable {x : Loom F} {d : Fan I (Fin x.a) (Fin x.h)} {B : Matrix I I F}
  {m : Format I (Key (Fin x.a) (Fin x.h)) F B x.2.1}
  {o : x.Index d} {a : ArrayFor d (Fin x.c) x.tray}
variable [Fintype I] [DecidableEq I]

variable {y : Answer} {L : ℕ}

def Nearby (x : Loom F) (t b : ℕ) :=
  ∃ D, Free (content x.tray) D ∧ 2*D.card + t = x.r ∧
    distance (givenPairs x.p x.k) D ≤ b

def Competitive (x : Loom F) (L : ℕ) (y : Answer) :=
  x.From L y ∧ Competes (content x.tray) (givenPairs x.p x.k) L (x.set y)

theorem upper_competitive [DecidableEq F] (p : 0 < x.r) (L : ℕ) :
    x.Competitive L (x.upper L) := by
  have c := Route.competes (x:=x.baseInput) (b:=x.start) (valid x.tray x.sized) p (Route.fast F) L
  rw [show pairsAt x.baseInput x.start = givenPairs x.p x.k from given_mask x.tray] at c
  exact ⟨upper_spec p L,c⟩

theorem middle_competitive [DecidableEq F] (p : 0 < x.r) (L : ℕ) :
    x.Competitive L (x.middle L) := by
  have c := Route.competes (x:=x.baseInput) (b:=x.start) (valid x.tray x.sized) p (Route.unitService (HI.first F)) L
  rw [show pairsAt x.baseInput x.start = givenPairs x.p x.k from given_mask x.tray] at c
  exact ⟨middle_spec p L,c⟩

theorem Describes.nearby (v : Describes x d o a m) (alt : Alt B)
    {T : Selection x.r} (u : T ⊆ loose x.r x.k)
    {C : Set (Fin x.a)} {G : Set (Fin x.c)} (c : Arraying.allowed d C)
    (t : NonsingularOn B (a.root G C T)) {b : ℕ}
    (size : ∀ z, x.pureChoices z = G → x.picked z = C → (x.used d z).card ≤ b) :
    x.Nearby T.card (4*b) := by
  obtain ⟨z,_,g,f,k,l⟩ := v.realize alt u c t
  exact ⟨_,k.free,k.2,l.trans (Nat.mul_le_mul_left _ (size z g f))⟩

theorem Competitive.compare (e : x.Competitive L y) {t b : ℕ}
    (h : x.Nearby t b) (g : t ≤ (x.left y).card) :
    ((x.left y).card-t)*x.length y ≤ (x.s-(x.left y).card)*b ∧ x.length y ≤ 2*L+b := by
  obtain ⟨D,f,d,l⟩ := h
  have a : 2*(x.set y).card+(x.left y).card = x.r := e.1.valid.2
  have c : 2*(givenPairs x.p x.k).card+(loose x.r x.k).card = x.r := x.sized.tall
  rw [loose_count] at c
  obtain ⟨p,q⟩ := e.2 D f (by omega)
  refine ⟨?_,q.trans (Nat.add_le_add_left l _)⟩
  rw [show (x.left y).card-t = 2*(D.card-(x.set y).card) by omega,
    show x.s-(x.left y).card = 2*((x.set y).card-(givenPairs x.p x.k).card) by omega,
    mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (p.trans (Nat.mul_le_mul_left _ l))

end Loom
end NR53.Rack
