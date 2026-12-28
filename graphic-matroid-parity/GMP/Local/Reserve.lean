import GMP.Local.Focus

/-!
# Reservation by a child containing the probe
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

theorem reserved (w : h.Witness i Q) (mj : j ∈ h.children i) (mz : z ∈ h.members j)
    (same : h.reaches i Q j) (high : h.target i Q < h.level z) :
    (∀ x, x ∉ h.directSlots i Q (h.level z)) ∧
    ∀ u, ¬ h.turning i Q (h.level z) u := by
  have lt := h.earlier w.keep mj
  have le : h.level z + h.base j ≤ h.day j := (h.range (h.mem_children.mp mj).1.1 mz).2.2
  have cheap : h.base j < h.level z := lt_trans same.1 (same.2.trans_lt high)
  let L := h.day i - h.level z
  have cap : h.gainAt i L Q i ≤ h.gainAt i L Q j := by
    have u : ¬ L ≤ h.base j := by unfold L; omega
    have v : ¬ h.day i < L + h.base j := by unfold L; omega
    unfold gainAt FoldPrice.gain
    rw [same.2]
    apply sub_le_sub_left
    unfold FoldPrice.tick
    rw [ite_eq_right u,ite_eq_right v]
    split_ifs <;> omega
  obtain ⟨_,_,_,p⟩ := w.paid
  rw [h.fold w.keep p L,← add_sum_erase _ _ mj] at cap
  have nonneg := sum_nonneg (s := (h.children i).erase j)
    (fun u _ => h.gain_nonneg i L Q u)
  have charge := h.raw_cost w.keep Q (h.level z)
  change _ ≤ ∑ e ∈ h.exposedEdges i (h.support ∅ Q).real, h.pulse i L e at charge
  constructor
  · intro x yes
    have c := card_pos.mpr (show (h.directSlots i Q (h.level z)).Nonempty from ⟨x,yes⟩)
    omega
  intro u turn
  obtain ⟨mu,busy,price,below⟩ := turn
  have diff : u ≠ j := fun eq => below.ne (eq ▸ same.2)
  have ge : h.gainAt i L Q u ≤ ∑ a ∈ (h.children i).erase j, h.gainAt i L Q a :=
    single_le_sum (fun _ _ => h.gain_nonneg _ _ _ _) (mem_erase.mpr ⟨diff,mu⟩)
  have pos : 0 < h.gainAt i L Q u := by
    have eq : L = h.target u Q := by unfold L; omega
    have lim := h.ceiling w.keep p mu
    rw [gainAt,eq]
    exact FoldPrice.last busy lim
  omega

theorem single_slot (w : h.Witness i Q) (high : h.target i Q < f)
    (upper : f ≤ h.day i) (mx : x ∈ h.directSlots i Q f) :
    (∀ y ∈ h.directSlots i Q f, y = x) ∧ ∀ j, ¬ h.turning i Q f j := by
  have count := h.slot_allowance w high upper
  refine ⟨fun y my => card_le_one.mp (by omega) y my x mx,?_⟩
  intro j turn
  have c := card_pos.mpr (show (h.directSlots i Q f).Nonempty from ⟨x,mx⟩)
  have d := card_pos.mpr (show (h.childSlots i Q f).Nonempty from ⟨j,h.turn_slot turn⟩)
  omega

theorem branch_slot (w : h.Witness i Q) (high : h.target i Q < f)
    (upper : f ≤ h.day i) (turn : h.turning i Q f j) :
    (∀ x, x ∉ h.directSlots i Q f) ∧ ∀ u, h.turning i Q f u → u = j := by
  have count := h.slot_allowance w high upper
  refine ⟨fun x mx => (h.single_slot w high upper mx).2 j turn,?_⟩
  exact fun u tu => card_le_one.mp (by omega) _ (h.turn_slot tu) _ (h.turn_slot turn)

end GMP.Panels.FrozenChart
