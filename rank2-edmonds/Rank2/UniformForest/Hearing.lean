import Rank2.UniformForest.Council
import Rank2.UniformForest.Response

/-! Compose review, request preparation, display, and answer. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Screening

variable {B E : Support m} {A : Wire} {c : ℕ}
    {I : Type} [Fintype I] {f : I → Fin p} {r : Bank A (Line m) I}
    {a : Bank A (Line m) Unit} {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {x : Activation.Spots m p} {s : Pointers E p} {d : Road m}
    {G : Tree B} {z : Fin m}

variable {Y : Memory m p} {J : Journal Y} {P : Draft J} {H : Draft.Shape J}
    {D : Sheet m} {l : Bits m} {F : Scan.Frames m} {i : P.Nodes}

variable {y : Directory m} {U : Support m} {t : Bundle P}
open scoped Classical

variable {j e : ℕ} {L : Draft.Families A H.draft} {Q : Depot A m (Channel p) Unit}


def fee (m e : ℕ) := 360*m+e+420

@[macro_inline] def hearing (ha : Active (H:=H) L c w) (tx : Reader q c j)
    (v : Activation.Inlet f r c b) (h₁ : 24+b+w ≤ c) (h₂ : 256 ≤ c)
    (hd : Describes D Y) (hx : x.Model H.spot) (hf : Decoded H.draft F)
    (hl : ∀ i, l.get i = H.draft.D i) (q₀ : Display Q c e) :
    FF' (Draft.hear H q f r L Q) Ruling.view c (fee m e) := by
  let d := Directory.build l F
  have hm := Directory.built hl hf
  unfold Draft.hear
  apply FF'.pad
  apply FF'.charge d (b:=150*m+160) ⟨hm.work,Nat.eq_zero_of_le_zero hm.peak⟩
  apply (inspect ha tx v h₁ hd hx hf hm.val).play.bind
    (b':=153*m+e+204+(2+fillW m 20+1)+1)
  · intro z
    apply (respond q₀ z hm.val h₂).bind (b':=2+fillW m 20+1)
    exact file A z
  · unfold fee fillW
    omega

end Screening
end Rank2.UniformForest
