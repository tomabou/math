import NR15.Flag.LeafOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}

open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
namespace Bound

open Front.Look

section
theorem policy_cut (pin : j ∈ α.zone) (names : ∀ i ∈ α.zone, ρ i = j)
    (clean : (tag x n).Fresh o α.zone)
    (label : ∀ k, x.root k.val = (root k).val)
    (a : Refill.Labels root ρ (.cut l α)) :
    AxisPolicyAt x o (.stretchBy l α) p := by
  intro i u
  have w : {k | (Spin.Structure.stretchBy l α).together k i} = α.zone :=
    Set.ext (fun k => and_iff_left u)
  have e : (x.cell i.val o).1 = j.val := by
    rw [before clean u,File.seed,label,(a i u).1,names i u]
  have g : x.pin n o i = j := by
    rw [File.pin,dite_eq_left (e.trans_lt j.isLt)]
    exact Fin.ext e

  rw [w,g]

  intro ρ g c base z q h prices piles pivot t
  apply Advised.empty
  rw [← (piles j pin).len,File.pile,before clean pin]
  rfl

variable (w : Spread x name τ b root)
include w
set_option maxHeartbeats 1300000 in
theorem Spread.policy
    (q : Upper.Routed (tag x n) (StoredAt n x.rows x.blocks) a o X ρ π p s P B)
    (label : Refill.Labels root ρ X)
    (even : X.FitsLeaves π s)
    (base : ∀ i ∈ X.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ X.zone, s i = tones n x.rows i)
    (clean : (tag x n).Fresh o X.zone) (fits : FitsInside X.full B E)
    (active : ∀ i ∈ X.zone, ∃ k, ticket τ i k)
    (visible : ∀ i ∈ X.zone, i ∉ X.hidden → Recording.label τ (root i) = Recording.label τ i) :
    AxisPolicyAt x (o+X.nodes) X.full p := by
  induction q with
  | real h =>
    exact w.real_policy h label (fun _ u => visible _ u (by simp [Upper.hidden])) active base paint clean
  | cut _ pin names _ _ => exact policy_cut pin names clean w.current label
  | @merge o c d ρ π p s P₁ P₂ B₁ B₂ left right sep h k =>
    have g := left.kept.taped.built
    have u := right.kept.taped.built
    obtain ⟨l,t⟩ := fits.join g.confined u.confined sep

    have p₁ := h label.1 even.1 (fun _ y => base _ (.inl y)) (fun _ y => paint _ (.inl y))
      (clean.sub Set.subset_union_left) l (fun _ y => active _ (.inl y))
      (fun _ y f => visible _ (.inl y) (fun b => Or.elim b f (fun z =>
        Set.disjoint_left.mp sep y (d.hidden_subset z))))
    have p₂ := k label.2 even.2 (fun _ y => base _ (.inr y)) (fun _ y => paint _ (.inr y))
      (clean.next sep left.kept.taped.span) t (fun _ y => active _ (.inr y))
      (fun _ y f => visible _ (.inr y) (fun b => Or.elim b (fun z =>
        Set.disjoint_left.mp sep.symm y (c.hidden_subset z)) f))
    rw [Upper.nodes,← Nat.add_assoc]
    exact p₁.merge p₂ sep right.kept.taped.span (Nat.le_add_right _ _)
  | @raise o d₀ ρ π p s P₀ A₀ l j v h A c pos held allow legal off cross sm range all entry data ih =>
    have d := c.kept.taped.built
    have child := d.down fits cross
    obtain ⟨_,_,t⟩ := upper_placed c w.current label even base paint clean child
    have z := ih label even base paint clean child active visible
    rw [Upper.nodes,← Nat.add_assoc]
    have u := w.status c label even base paint clean child active visible
    intro i y
    have r : {k | (Upper.rise l d₀).full.together k i} = d₀.zone := Set.ext (fun k => and_iff_left y)
    rw [r,(raised entry y (t.live y).price).pin]
    exact AxisPolicyAt.certify t u entry z pos held
  | adjust _ _ y v =>
    have t := v (label.congr (fun _ q => (y _ q).2.2.2.symm))
      (even.congr (fun _ q => ⟨(y _ q).1.symm,(y _ q).2.2.1.symm⟩))
      (fun _ q => (y _ q).1.trans (base _ q)) (fun _ q => (y _ q).2.2.1.trans (paint _ q))
      clean fits active visible
    intro i h
    exact (t i h).change le_rfl (fun k u => (y k (Spin.Structure.member u).1).2.1.symm)
      (fun _ _ => rfl) (fun _ _ _ a b => (a.not_gt b).elim)

end
end Bound

end NR53.Branched.Rescan.Period

