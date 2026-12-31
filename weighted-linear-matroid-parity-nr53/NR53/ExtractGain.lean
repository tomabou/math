import NR53.ExtractUnits

/-! The prescribed real singleton set has exactly twice the increase in the ordinary pair count. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack
namespace Extract
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N}

theorem number (h : x.left y ⊆ loose x.r x.k) :
    (fixed a y).card + (x.left y).card = x.s := by
  let V := univ.filter (fun j : ↥(loose x.r x.k) => j.val ∉ x.left y)
  have g : V.image Subtype.val = loose x.r x.k \ x.left y := by
    ext i
    constructor
    · intro e
      obtain ⟨j,t,rfl⟩ := mem_image.mp e
      exact mem_sdiff.mpr ⟨j.property,(mem_filter.mp t).2⟩
    · intro e
      obtain ⟨l,m⟩ := mem_sdiff.mp e
      exact mem_image.mpr ⟨⟨_,l⟩,mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩
  change (V.image (singlesAt a)).card + _ = _
  rw [card_image_of_injective V unit_inj,← card_image_of_injective V Subtype.val_injective,
    g,card_sdiff_add_card_eq_card h,Loom.loose_count]

theorem size {L : ℕ} (v : x.From L y) :
    (fixed a y).card = 2*x.profit y := by
  have s : x.left y ⊆ loose x.r x.k := by
    have m : x.left y ⊆ singles (program x.tray) := v.units
    rwa [loose_mask] at m
  have e := number (a:=a) s
  have u := v.volume
  omega

end Extract
end NR53.Recovery
