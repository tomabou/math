import NR15.Tier.FaceProfile
/-! The compressed change of coordinates affects only a linearly
bounded number of real outputs in each component. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR53.Skew Matrix Finset NR53.Front NR15.Tier.Stream
open NR53.Phys.Bands NR53.Phys.Bands.Level
open NR15.Tier.Wire.Reader (run Computed Shelved)
variable {F : Type} [Field F] [DecidableEq F] (x : Hand F)

def target (k : ℕ) := map x (axisAt x k)
def altered (k : ℕ) := decide (target x k ≠ 0)
def changeList := index (altered x) (2*pairs x)
abbrev changed := (changeList x).1
abbrev atSlot := (changeList x).2.1
abbrev keySlot := (changeList x).2.2

theorem numbered_changes : Indexed (altered x) (2*pairs x) (changeList x) :=
  indexed .. 

def moved (i : Fin (changed x)) := (number x).symm (mapSlot (numbered_changes x) i)
theorem moved_num (i : Fin (changed x)) : (number x (moved x i)).val = atSlot x i.val :=
  congrArg Fin.val ((number x).apply_symm_apply _)
theorem moved_inj : Function.Injective (moved x) :=
  (number x).symm.injective.comp (map_inj (numbered_changes x))

namespace Site
variable {x} {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n} {f : Axis x ↪ Fin n}
  {C Y : Matrix (Fin n) (Fin n) F} {u W : Fin n → Fin n → F}
  (h : Site x X ρ j f) (b : Computed X ρ C u Y W)
include h b

theorem each (y : Shelved X ρ C) (i : Fin (changed x)) :
    ∃ k : Fin (slots x).1, Print.pivot (Deal.file x) ((slots x).2 k.val) =
      (f (moved x i)).val := by
  obtain ⟨E,V,_,_,_,T,D,g,M,c,_⟩ := y
  have r := (numbered_changes x).lower i.val i.isLt
  have t : target x (atSlot x i.val) ≠ 0 := of_decide_eq_true r.2.1
  rw [← moved_num,target,h.address,h.view.map] at t
  obtain ⟨k,l,v,_⟩ := b.dirty _ t
  have a : Deal.file x = Print.file X := h.view.file
  have e : board x = X := congrArg (fun v => v.2.1) a
  have m : owns x k = true := by
    rw [owns,a,show Print.file X = (run X).1 by rfl,v,owner,e,h.root,
      c.sound.own,h.member,decide_eq_true_eq.mpr rfl,Bool.or_true]
  obtain ⟨d,w,r⟩ := h.listed.all k (l.trans_le (Nat.le_succ _)) m
  exact ⟨⟨d,w⟩,by rw [a,r];exact v⟩

theorem change_bound (y : Shelved X ρ C) : changed x ≤ 4*rows x+3 := by
  choose g e using h.each b y
  have a : Function.Injective g := by
    intro i l r
    apply moved_inj x
    apply f.injective
    rw [Fin.ext_iff,← e,← e,r]
  have z := Fintype.card_le_of_injective g a
  rw [Fintype.card_fin,Fintype.card_fin] at z
  obtain ⟨_,_,_,_,_,_,_,_,_,c,_⟩ := y
  exact z.trans (h.wire_bound c)
end Site

end NR15.Tier.Deal
