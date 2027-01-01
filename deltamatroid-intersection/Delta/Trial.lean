module

public import Delta.Load

/-! One trial, including the test for a singular root. -/
@[expose] public section

namespace Delta
open Matrix Polynomial View Mode
open scoped symmDiff
noncomputable section

variable {W F : Type*} [Field F] {E : Type} [Fintype E] [DecidableEq E]
    {Γ : View W F} {I : W → Input E F} {α : W → E → F} {q : Board E}
    {r : Rate} {D p : ℕ}

def TrialEnd (I : W → Input E F) (α : W → E → F) (Γ : View W F) :=
  ∃ o : Option (Finset E), ∀ w, Γ.live w → (I w).TrialOK (α w) o

def trialCost (p D n : ℕ) := 6000*layer p D*n*(Nat.clog 2 n+1)

theorem cardWide (E : Type*) [Fintype E] : Fintype.card (Wide E) = 4*Fintype.card E := by
  unfold Wide
  rw [Fintype.card_sum,cardPair]; omega

theorem trial_finish (f : Fast W F r D p)
    (h : Loaded Γ I α q) (room : Room r D (Fintype.card E) (mass (initialShift q.rho)))
    (z : Projected (fun w => (I w).graph) (fun w => (I w).yes)
      (fun w => (I w).no (α w)) (initialShift q.rho) Γ) :
    Plan r Γ (900*layer p D*Fintype.card E + rcost p D (Fintype.card E)) (TrialEnd I α) := by
  rcases z with fail|⟨U,t,ha,hb,ht,valid⟩
  · refine Plan.pure ⟨none,fun w hw => (I w).trial_none ?_⟩
    rw [← Input.graph_det]
    exact by_contra fun ne => fail w hw ((onto_square _).mpr ne).top
  have hh := room.reduce room.pos le_rfl ht
  have hp := hh.pos
  have hl := hh.limit
  have hd := hh.size
  have hs := hh.shifts
  have lim : Limits r D (Fintype.card (Pair E)) (Fintype.card (Pair E)) (mass t) := by
    rw [cardPair]
    constructor <;> omega
  let A := fun w => (I w).yes * U w
  let B := fun w => (I w).no (α w) * U w
  have ba (w) (hw : Γ.live w) : Bound (A w) 0 t := (valid w hw).2.1
  have bb (w) (hw : Γ.live w) : Bound (B w) 0 t := (valid w hw).2.2
  have check : Plan r Γ (900*layer p D*Fintype.card E)
      (KResult (fun w => A w + B w) t (Fin 0)) := by
    have cost : (Fintype.card (Pair E)*(mass t + Fintype.card (Pair E))*1 +
        kcost p D (Fintype.card (Pair E))) ≤ 900*layer p D*Fintype.card E := by
      rw [cardPair]
      have hd' := size_le_layer f.pos D
      have e := Nat.mul_le_mul_left (2*Fintype.card E)
        (by omega : mass t + 2*Fintype.card E ≤ 2*layer p D)
      linarith only [e,kcost_bound p (le_refl (2*Fintype.card E)) (by omega : 2*Fintype.card E ≤ D),
        Nat.zero_le (layer p D*Fintype.card E)]
    refine Plan.weaken ((addP (r := r) ha hb ba bb).bind ?_) cost
    intro Δ d c
    exact kernel f (Fin 0) (by simp) lim c (fun w hw => (ba w (d.1 w hw)).add (bb w (d.1 w hw)))
  refine check.bind ?_
  rintro Δ d (fail|⟨_,_,_,_,suc⟩)
  · refine Plan.pure ⟨none,fun w hw => (I w).trial_none ?_⟩
    rw [← Input.graph_det]
    apply by_contra
    intro ne
    exact fail w hw ((onto_square _).mpr (((valid w (d.1 w hw)).1.ne _ _ star).mp ne))
  have root (w) (hw : Δ.live w) :
      (stacked (I w).graph (I w).yes ((I w).no (α w)) star).det ≠ 0 :=
    ((valid w (d.1 w hw)).1.ne _ _ star).mpr ((onto_square _).mp (suc w hw).1.onto)
  have ready (w) (hw : Δ.live w) : Ready (A w) (B w) := by
    apply (valid w (d.1 w hw)).1.child (root w hw)
    rw [Input.linked_graph]
    exact (I w).step _
  refine (recover f hh (ha.mono d) (hb.mono d)
    (fun w hw => ba _ (d.1 w hw)) (fun w hw => bb _ (d.1 w hw)) ready).post ?_
  rintro Λ l ⟨Z,hz⟩
  refine ⟨some (Z ∆ q.neg), fun w hw => ?_⟩
  rw [← h.same w ((d.trans l).1 w hw)]
  apply (I w).trial_some Z
  · rw [← Input.graph_det]
    exact root w (l.1 w hw)
  · rw [← Input.linked_graph]
    exact ((valid w ((d.trans l).1 w hw)).1.link (root w (l.1 w hw)) _ _).mpr (hz w hw)

theorem trial (f : Fast W F r D p) (h : Loaded Γ I α q) (hn : 0 < Fintype.card E)
    (hl : 40*Fintype.card E ≤ r.limit) (hd : 32*q.size ≤ D) :
    Plan r Γ (trialCost p D (Fintype.card E)) (TrialEnd I α) := by
  let s := initialShift q.rho
  have hq : 32*(Fintype.card E + mass q.rho) ≤ D := hd
  have hs : mass s = 2 * mass q.rho := initial_mass _
  have room : Room r D (Fintype.card E) (mass s) := by constructor <;> omega
  have lim : Limits r D (Fintype.card (Pair E)) (Fintype.card (Wide E)) (mass s) := by
    rw [cardPair,cardWide]
    constructor <;> omega
  have cost : (Fintype.card (Pair E)*Fintype.card (Pair E)*1 +
      Fintype.card (Pair E)*(mass s + Fintype.card (Wide E))*1 +
      500*layer p D*Fintype.card (Wide E)) +
      (900*layer p D*Fintype.card E + rcost p D (Fintype.card E)) ≤
      trialCost p D (Fintype.card E) := by
    rw [cardPair,cardWide]
    unfold rcost trialCost
    have hd' := size_le_layer f.pos D
    have m := Nat.mul_le_mul_left (2*Fintype.card E)
      (by omega : 2*Fintype.card E + (mass s + 4*Fintype.card E) ≤ layer p D)
    linarith only [m,Nat.zero_le (layer p D*Fintype.card E),
      Nat.zero_le (layer p D*Fintype.card E*Nat.clog 2 (Fintype.card E))]
  have z : Plan r Γ (Fintype.card (Pair E)*Fintype.card (Pair E)*1 +
      Fintype.card (Pair E)*(mass s + Fintype.card (Wide E))*1 +
      500*layer p D*Fintype.card (Wide E)) (Projected (fun w => (I w).graph)
        (fun w => (I w).yes) (fun w => (I w).no (α w)) s) := by
    refine (h.graph.both h.no (fun _ _ e v => v.mono e) (fun _ _ e v => v.mono e)).bind ?_
    intro Δ d y
    exact project f lim y.1 (Δ.pzero.cols ((h.mono d).pair.1.const)) y.2
      (fun w _ => (I w).graph_bound _) (fun w _ => (I w).yes_bound _) (h.mono d).bound
  exact Plan.weaken (z.bind fun _ d y => trial_finish f (h.mono d) room y) cost

end
end Delta
