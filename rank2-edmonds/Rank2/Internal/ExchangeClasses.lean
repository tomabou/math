import Rank2.Internal.ExchangeMotion

/-! A relation between labels on opposite ends of edges forces the
first label to be constant outside the exchanged vertex. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Exchange
open Rank2.Prime (P Q R H Edge Far gap Standard clean Full Half Positive Silent)
open Pulse (Rigid)
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l t : Fin m}
    {s u x y : K}

structure Labels (W : Cells m K) (t : Fin m) (f g : Fin m → K) : Prop where
  outer : ∀ ⦃i j⦄, Far W i t → j ≠ t → Edge W i j → f i = f j
  fixed : ∀ ⦃i j⦄, Edge W i t → Edge W j t → f i = f j → g i = g j
  swap : ∀ ⦃i j⦄, Edge W i t → Edge W j t → f i ≠ f j → (Edge W i j ↔ g i ≠ g j)

namespace Labels
variable {f g : Fin m → K} (h : Labels W t f g)
include h

theorem pin (hi : i ≠ t) (hj : j ≠ t) (hn : f i ≠ f j) (e : Edge W i j) :
    Edge W i t := fun hi' => hn (h.outer ⟨hi,hi'⟩ hj e)

theorem class_small (hp : Naji.Prime (Edge W)) (hi : i ≠ t) (hj : j ≠ t)
    (hn : f i ≠ f j) : {k | k ≠ t ∧ f k = f i}.Subsingleton := by
  let S := {k | k ≠ t ∧ f k = f i}
  have hb (k) (hk : k ∈ S) (l) (hl : l ∈ Sᶜ) (e : Edge W k l) : Edge W k t := by
    by_cases hlt : l = t
    · rw [←hlt]; exact e
    exact h.pin hk.1 hlt (fun he => hl ⟨hlt,he.symm.trans hk.2⟩) e
  have hr : Naji.Rectangle (Edge W) S Sᶜ := by
    apply Naji.Rectangle.of_factor (Edge W · t) (fun l => ∃ u ∈ S, Edge W u l)
    intro k hk l hl
    refine ⟨fun e => ⟨hb k hk l hl e,k,hk,e⟩,?_⟩
    rintro ⟨ek,u,hu,e⟩
    by_cases hlt : l = t
    · rw [hlt]; exact ek
    have eu := hb u hu l hl e
    have kn : f k ≠ f l := fun g => hl ⟨hlt,g.symm.trans hk.2⟩
    have un : f u ≠ f l := fun g => hl ⟨hlt,g.symm.trans hu.2⟩
    have el := h.pin hlt hu.1 (Ne.symm un) (hp.symm e)
    rw [h.swap ek el kn,h.fixed ek eu (hk.2.trans hu.2.symm)]
    exact (h.swap eu el un).mp e
  exact (hp.simple S hr).resolve_right (fun hh => hj
    (hh (fun g => hn g.2.symm) (fun g => g.1 rfl)))

theorem constant (hp : Naji.Prime (Edge W)) (hi : i ≠ t) (hj : j ≠ t) : f i = f j := by
  by_contra he
  have small (k) (hk : k ≠ t) : {l | l ≠ t ∧ f l = f k}.Subsingleton := by
    by_cases hh : f k = f i
    · exact h.class_small hp hk hj (hh ▸ he)
    exact h.class_small hp hk hi hh
  have inj (k l) (hk : k ≠ t) (hl : l ≠ t) (hkl : k ≠ l) : f k ≠ f l :=
    fun e => hkl (small l hl ⟨hk,e⟩ ⟨hl,rfl⟩)
  have all (k) (hk : k ≠ t) : Edge W k t := by
    obtain ⟨l,hlk,hl,e⟩ := hp.other k t hk
    exact h.pin hk hl (inj k l hk hl hlk.symm) e
  have apart (k l) (hk : k ≠ t) (hl : l ≠ t) (hkl : k ≠ l) : g k ≠ g l := by
    intro eq
    apply hp.twin hkl
    intro u huk hul
    by_cases e : u = t
    · rw [e]; exact iff_of_true (all k hk) (all l hl)
    rw [h.swap (all k hk) (all u e) (inj k u hk e huk.symm),
      h.swap (all l hl) (all u e) (inj l u hl e hul.symm),eq]
  obtain ⟨k,l,hk,hl,hn⟩ := off_far hp t
  exact (h.swap (all k hk) (all l hl) (inj k l hk hl hn.1)).mpr (apart k l hk hl hn.1) hn.2

end Labels
end Rank2.Internal.Exchange
