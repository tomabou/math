import NR53.TierDistance
import NR53.HIEntry

/-! The converse direction of the selector distance bound. For arbitrary
root choices, realize *those same choices* by a completed ordinary basis.
This construction is used for analysis only. -/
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

open Arraying

theorem Describes.realize (v : Describes x d o a m) (alt : Alt B)
    {T : Selection x.r} (u : T ⊆ loose x.r x.k)
    {C : Set (Fin x.a)} {G : Set (Fin x.c)} (c : allowed d C)
    (t : NonsingularOn B (a.root G C T)) :
    ∃ y : Answer, x.left y = T ∧ x.pureChoices y = G ∧ x.picked y = C ∧
      Completed (content x.tray) (x.set y) T ∧ x.length y ≤ 4*(x.used d y).card := by
  obtain ⟨Y,Z,z⟩ := (aligned_exists (d := d) (C := C)).mpr c
  have h : rowsPart (extend d G Y Z C) = Y := by
    ext j
    exact ⟨fun ⟨_,e⟩ => e,fun e => ⟨((z.switches j).mp e).1,e⟩⟩
  have s : d.Aligned (rowsPart (extend d G Y Z C)) (gatePart (extend d G Y Z C))
      (optionPart (extend d G Y Z C)) := by rw [h]; exact z
  obtain ⟨K,k,l⟩ := (v.tagged.wired alt).realizes u (extend d G Y Z C) s t
  let y := HI.output K T
  have hK : x.set y = K := (HI.output_ok x.baseInput K T).1
  have hT : x.left y = T := (HI.output_ok x.baseInput K T).2
  have eq := v.output y
  dsimp only at eq
  rw [hK,l] at eq
  have hC : x.picked y = C := eq.2.symm
  refine ⟨y,hT,eq.1.symm,hC,hK.symm ▸ k,?_⟩
  have g := group_limit (d:=d) (x:=x) (y:=y) (by rwa [hC])
  have i := o.insertions y
  have a₁ : 2*(x.set y).card + T.card = x.r := by rw [hK]; exact k.2
  have a₂ : 2*(givenPairs x.p x.k).card + (loose x.r x.k).card = x.r := x.sized.tall
  have b := card_le_card u
  have w := card_sdiff_add_card_inter (givenPairs x.p x.k) (x.set y)
  have p := card_sdiff_add_card_inter (x.set y) (givenPairs x.p x.k)
  rw [inter_comm] at w
  unfold length distance used
  rw [card_disjSum]
  omega

end Loom
end NR53.Rack
