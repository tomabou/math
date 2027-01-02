import NR53.WideLabTracked
import NR15.Tier.YkEcho
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Track
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Skew
open Finset Module Matrix NR15.Height
open scoped Classical
variable {F I : Type} [Field F]
variable [DecidableEq I] [Fintype I]
  {x y z : Wedge.Ext F (I → F)} {a b l w o d e β : ℤ}
  {p q s π : I → ℤ} {θ η : Option ℤ}
  {X Y : List I} {i j k : I} {L J Δ : Set I} {A : Form F (I → F)} {v : I → F}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {P Q R S : FamilyOut F I}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {r : Bool}
variable {κ₁ : Archive F I} {ρ : I → I} {α : Upper I} {π₀ : I → ℤ}


namespace Rewind

def Moves (B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)) (q p : I → ℤ) (w : ℤ) :=
  ∀ ⦃u x y⦄, Exposure q 0 u 0 x y → Exposure p 0 (u+w) 0 (B x) (E y)

theorem moves {s' : I → ℤ} (a : BlockStep L p s q s' B E X w b x)
    (g : AgreesAway q s' p s L) : Moves (rewind B X) (rewind E X) q p w := by
  intro u z t h
  replace h := h.polys
  induction h with
  | zero => rw [map_zero,map_zero];exact .zero
  | add _ _ i j => rw [map_add,map_add];exact i.add j
  | scale c _ i => rw [map_smul,map_smul];exact i.scale c
  | leaf Z _ m v =>
    have d := erase_side (unturned ((a.based g).law (Exposure.of_term (F:=F) q s' Z)) a.nodup)
    rw [a.cost] at d
    split
    next h => exact d.change (by rw [h]) rfl
    next h => rw [map_zero];exact d.up (by omega)

theorem inverse (a : Moves B E q p w) (m : Exposure p 0 (d+w) 0 (B z) y) :
    Exposure q 0 d 0 z (E.symm y) := by
  obtain ⟨u,h⟩ := initial q z
  suffices ∀ n : ℕ, Bound q (d+(n:ℤ)) z → Bound q d z by
    obtain ⟨r,v⟩ := this (u-d).toNat (h.expand (by omega))
    rw [← identical (a v) m,E.symm_apply_apply]
    exact v
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rintro ⟨r,f⟩
    have g : E r = 0 := identical (a f) (m.up (by omega))
    have j : r = 0 := E.injective (g.trans (map_zero E).symm)
    have k := drop f
    rw [j,sub_zero,show d+((n+1:ℕ):ℤ)-1 = d+(n:ℤ) by omega] at k
    exact ih k

end Rewind
end NR15.Tier.Track
