import FastLDMI.Global.Grid.Order

/-! # Completeness and cost of the sweep order -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Sweep
open Numeric Numeric.Entry Distance Arbor Pulse Spans
noncomputable section

variable {T W V : Type} [DecidableEq W] {B : Numeric.Tree T W}
    {e f u v w r x y : W} {s t : W → Bool}
    {l : List (W × W × W)} {d a b : W → ℕ}
    {D : MatrixD V W} {N : ℕ}

variable {z : Block W}

theorem choose_ok (h : B.Shape) (k : Packed B r z)
    (f : frontier B z.1 e) : Added B r z (chooseEdge B z e).val := by
  simp only [chooseEdge,bind_val,Pulse.fst,Pulse.read,test_val]
  split
  · rename_i m
    exact append k ⟨h,f.1,.inl ⟨rfl,rfl⟩⟩ m (Bool.eq_false_iff.mpr fun w => f.2 (m.trans w.symm))
  rename_i m
  have n := Bool.eq_false_iff.mpr m
  apply append k ⟨h,f.1,.inr ⟨rfl,rfl⟩⟩ _ n
  by_contra! v; exact f.2 (n.trans (Bool.eq_false_iff.mpr v).symm)

theorem add_ok (a : Axis W) (h : B.Shape) (k : Packed B r z) (i : W) :
    Added B r z (add a B z i).val := by
  have c := first_spec a B z.1
  simp only [add,bind_val,Pulse.fst]
  cases x : (Spans.first a B z.1).val with
  | some e => rw [x] at c; exact choose_ok h k c
  | none =>
    rw [x] at c
    have t : missing B z.1 = ∅ := by
      by_contra n
      obtain ⟨e,f⟩ := accessible h (k.trail.inside k.root) k.root (nonempty_iff_ne_empty.mpr n)
      exact c _ f
    exact ⟨k,show (missing B z.1).card ≤ _ from by simp [t],Nat.le_succ _⟩

theorem steps (a : Axis W) (h : B.Shape) (k : Packed B r z) (m : List W) :
    let y := (Pulse.walk (add a B) z m).val
    Packed B r y ∧ (missing B y.1).card ≤ (missing B z.1).card-m.length ∧
      y.2.length ≤ z.2.length + m.length := by
  induction m generalizing z with
  | nil => exact ⟨k,le_rfl,le_rfl⟩
  | cons i m ih =>
    have b := add_ok a h k i
    obtain ⟨p,c,l⟩ := ih b.packed
    refine ⟨p,c.trans ?_,l.trans ?_⟩
    · rw [List.length_cons]; have := b.count; omega
    rw [List.length_cons]; have := b.length; omega

def build (a : Axis W) (B : Numeric.Tree T W) (r : W) := do
  let z ← seed a r
  let p ← ref a.indices
  Pulse.walk (add a B) z p

theorem build_le (a : Axis W) (B : Numeric.Tree T W) (r : W) :
    (build a B r).time ≤ 30+a.len*7+a.len*(87+a.len*56) := by
  have v := seed_time a r
  have t := Pulse.walk_le (add_time a B) (seed a r).val a.indices
  rw [show 80+a.len*56+7 = 87+a.len*56 by omega] at t
  unfold Axis.len at *
  simp only [build,bind_time,bind_val,ref_time,ref_val]
  omega

theorem build_ok (a : Axis W) (h : B.Shape) (v : r ∈ B.verts) :
    let z := (build a B r).val
    Trail B z.1 z.2 ∧ (∀ i ∈ B.verts, z.1 i = true) ∧ z.2.length ≤ a.len := by
  have p : Packed B r (seed a r).val :=
    ⟨.begin v,show decide (r = r) = true by simp⟩
  obtain ⟨k,c,g⟩ := steps a h p a.indices
  have b : (missing B (seed a r).val.1).card ≤ a.indices.length := by
    have t : B.verts ⊆ a.indices.toFinset := fun i _ => List.mem_toFinset.mpr (a.contains i)
    exact ((card_le_card (filter_subset ..)).trans (card_le_card t)).trans (List.toFinset_card_le _)
  have f : missing B (build a B r).val.1 = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (c.trans (Nat.sub_eq_zero_of_le b).le))
  refine ⟨k.trail,?_,g.trans (Nat.zero_add _).le⟩
  intro i e
  cases j : (build a B r).val.1 i with
  | true => rfl
  | false =>
    have w : i ∈ missing B (build a B r).val.1 := mem_filter.mpr ⟨e,j⟩
    rw [f] at w
    exact False.elim (notMem_empty _ w)

end
end FastLDMI.Global.Sweep
