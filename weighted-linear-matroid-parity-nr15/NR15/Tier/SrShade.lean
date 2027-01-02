import NR15.Tier.SrBridge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {s : Bundle F} {probe : ℕ → Fin n → F}
open NR53.Wedge.Spin NR53.Phys.Reader NR53.Branched NR53.Branched.Refill
variable {V X Y : Type} [Fintype V] [Fintype X] {pivot : Fin n}
  {times : V → ℤ} {arm : V → Fin n → F} {τ : Reprice.Task X n}
  {q r₀ : Fin n → Y} {π p : Fin n → ℤ} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)} {labels : Mem ℕ} {fees : Mem ℤ}
variable {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)} {g₀ : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
  {file : Refill.File F} {budget : ℕ}
variable {b : Started τ r₀ a pivot price delay K G arm W color κ π p labels fees u budget z}
  {N : (Fin n → F) →ₗ[F] (Fin n → F)}
open Archive
open NR53.Phys.Reader.Collect

structure Delta (h h' : Pile F) : Prop where
  incr : h'.2.1 ≤ h.2.1 + 1
  decr : h.2.1 ≤ h'.2.1 + 1
  loose : ∀ j < h.2.1, j < h'.2.1 → h.2.2 j = h'.2.2 j

theorem delta_install (d : Front.Data F) (c : MapData F) (h : Pile F) (k i : ℕ) :
    let q := Front.install (Front.blocked d c) d c k i h
    Delta h (if q.1 then Pile.pop q.2 else q.2) := by
  simp only [Front.install]
  split_ifs <;> simp only [Pile.add,Pile.resize,Pile.pop,Bool.false_eq_true,ite_false] <;>
    refine ⟨by first | omega | dsimp only; omega,by first | omega | dsimp only; omega,?_⟩ <;>
    intro j p v <;> simp only [store,ite_eq_right p.ne]

theorem delta_step (i : ℕ) (v : i < cols z) :
    Delta (z.2 i) ((hopBack z).2 i) := by
  let a := z.1.1.1.1
  let c := contact z
  let k := elapsed z
  let w := climb z
  have t : w.2 i = Front.install (Front.blocked a c) a c k i (z.2 i) :=
    tab_in (false,blankPile F) (fun j => Front.install (Front.blocked a c) a c k j (z.2 j)) v
  have l : (hopBack z).2 i = popAt w.2 i := tab_in (blankPile F) (popAt w.2) v
  rw [l,popAt,t]
  exact delta_install a c (z.2 i) k i

def repaint (d : Front.Data F) (h h' : Pile F) : Pile F :=
  (h'.1,h'.2.1,
    if h.2.1 < h'.2.1 then store h.2.2 h.2.1 (fill d (h'.2.2 h.2.1))
    else if h'.2.1 < h.2.1 then store h.2.2 h'.2.1 ((blankPile F).2.2 0)
    else h.2.2)

theorem painted {h h' : Pile F} (r : Delta h h') (d : Front.Data F) :
    repaint d (canon d h) (thinPile h') = canon d h' := by
  have t := r.incr
  have y := r.decr
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext j
  change (if h.2.1 < h'.2.1 then
      store (tab ((blankPile F).2.2 0) h.2.1 (fun i => fill d (h.2.2 i))) h.2.1
        (fill d (h'.2.2 h.2.1))
    else if h'.2.1 < h.2.1 then
      store (tab ((blankPile F).2.2 0) h.2.1 (fun i => fill d (h.2.2 i))) h'.2.1
        ((blankPile F).2.2 0)
    else tab ((blankPile F).2.2 0) h.2.1 (fun i => fill d (h.2.2 i))) j =
      tab ((blankPile F).2.2 0) h'.2.1 (fun i => fill d (h'.2.2 i)) j
  simp only [ite_apply,store]
  by_cases a : j < h.2.1
  · by_cases b : j < h'.2.1
    · rw [tab_in _ _ a,tab_in _ _ b,r.loose j a b]
      split_ifs <;> first | rfl | omega
    rw [tab_out _ _ (le_of_not_gt b),ite_eq_right (by omega : ¬ h.2.1 < h'.2.1),
       ite_eq_left (by omega : h'.2.1 < h.2.1),ite_eq_left (by omega : j = h'.2.1)]
  by_cases b : j < h'.2.1
  · rw [tab_in _ _ b,ite_eq_left (by omega : h.2.1 < h'.2.1),
      ite_eq_left (by omega : j = h.2.1),show h.2.1 = j by omega]
  rw [tab_out _ _ (le_of_not_gt a),tab_out _ _ (le_of_not_gt b)]
  split_ifs <;> first | rfl | omega

end NR15.Small.Screen

