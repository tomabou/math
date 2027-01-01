import Axis

/-! # The interaction lemma for an arbitrary independent set
and a normalized residual system -/

open Filter RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank.Net
variable {I F : Type*} [Field F] [DecidableEq I] [Fintype I]
    {p : Net I F} {S T : I → Prop} {i j : I}

omit [DecidableEq I] in
theorem input_open (p : Net I F) (i : I) :
    OpenLine (fun x => p.OK x ∧ (p.move x).b i ≠ 0) :=
  fun _ _ _ h => (OK_line h.1).1.and ((b_line h.1 i).nz h.2)

variable [Infinite F]

theorem Frame.interaction (fr : p.Frame S) (zero : ¬ p.N S)
    (hi : S i) (hj : S j) (sub : ∀ ⦃k⦄, T k → S k)
    (absent : p.H i j = 0) (indep : ∀ k, T k → ∀ l, T l → p.H k l = 0)
    (near : ∀ k, T k → p.H k j ≠ 0)
    (kind : (∀ k, T k → p.H i k = 0) ∨ (∀ k, T k → p.H i k ≠ 0))
    (pairs : ∀ k, T k → ∀ l, T l → k ≠ l → ¬ p.E (support [j]) k l)
    (axes : ∀ k, T k → ¬ p.E (support [k]) i j) :
    ¬ p.E T i j := by
  classical
  intro h
  have start : Reach T (fun x => p.OK x ∧ (p.move x).b i ≠ 0) :=
    ⟨0, On.zero _,p.OK_zero,by simpa using fr.b_nz hi⟩
  obtain ⟨x,on,⟨ok,ne⟩,_,bnz⟩ :=
    reach_and (p.open_edge i j) (p.input_open i) h start
  apply ne
  let v := fun k : Subtype T => p.R x p.b k.val
  let w := fun k : Subtype T => p.R x (p.C (ins j ((p.move x).b j))) k.val
  let A := fun k : Subtype T => p.block k.val j
  let B := fun k : Subtype T => p.block j k.val
  let U := fun k : Subtype T => p.block i k.val
  have hi' := orthogonal zero (on.mono sub) ok hi
  have hj' := orthogonal zero (on.mono sub) ok hj
  have eb := fr.move_b hi ok on
  have ej := fr.move_b hj ok on
  let y := (p.move x).b j
  have hw (k : Subtype T) :
      w k = x k.val • (A k (e F + ∑ l, B l (v l)) +
        ∑ l, p.subBlock T k l (w l)) := by
    have h := R_sub ok on (p.C (ins j y)) k.val
    rw [← ej]
    exact h
  rw [fr.move_row sub hj ok on] at hj'
  have hj'' : (e F + ∑ k, B k (v k)).2 + ∑ k, (w k).2 = 0 := by
    rw [← ej]
    exact hj'
  rw [eb] at bnz hi'
  obtain ⟨q,hq,hq'⟩ := third (F := F)
  have step := localElimination (p.subBlock T) A B U (p.block i j)
    (fun k => x k.val) v w ((p.move x).row i) q hq hq'
    (sub_regular ok on) (fr.solves sub ok on) hw
  have a : ∀ k, (A k (e F)).2 ≠ 0 := by
    intro k
    exact (fr.H_eq (sub k.property) hj) ▸ near _ k.property
  have b : (∀ k, (U k (e F)).2 = 0) ∨ (∀ k, (U k (e F)).2 ≠ 0) := by
    rcases kind with z|n
    · exact Or.inl fun k => (fr.H_eq hi (sub k.property)) ▸ z _ k.property
    · exact Or.inr fun k => (fr.H_eq hi (sub k.property)) ▸ n _ k.property
  have c : ∀ k l, (p.subBlock T k l (e F)).2 = 0 := by
    intro k l
    exact (fr.H_eq (sub k.property) (sub l.property)) ▸ indep _ k.property _ l.property
  rw [fr.H_eq hi hj] at absent
  have e0 := step a b absent c (fun k => (fr k.val (sub k.property)).2.2)
    (fun k => fr.tests zero (sub k.property) hj)
    (fun k l kl => fr.axis_test zero (sub k.property) (sub l.property) hj
      (pairs _ k.property _ l.property (fun e => kl (Subtype.ext e))))
    (fun k => fr.axis_test zero hi hj (sub k.property) (axes _ k.property))
    bnz hi' hj''
  rw [← ej] at e0
  rw [H,move_block ok on]
  exact e0

end SymbolicRank.Net

