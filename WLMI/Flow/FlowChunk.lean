import WLMI.Flow.FlowClip

/-! # Charging a complete batch even when the consumer stops in the middle -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flow
open Function Finset
variable {V : Type} [DecidableEq V]
  {G : V → List V} {S A B C D H L : Finset V}
  {p q u w y z : List (Tok V)}
  {i j k : V}

  {h b d t : ℕ} {e : Tok V}
open List

open Model LV
variable {K X Y Z U P Q : Type} [Field K] [DecidableEq K]
  {ε ρ N l δ : ℕ}
  {seed : Bits N l → U}

variable {R E : ℕ} {f : Step X (Tok V)} {g : Step Y Z}
  {x x' : X} {j₀ j₁ : Y} {r : List Z}

theorem Charged.append (k : Clip H h b 0 p)
    (a : Segment f x p x') (c : Segment g j₀ r j₁)
    (len : r.length = p.length)
    (bill : spent g j₀ r.length ≤ spent f x p.length + (R*b+E*p.length))
    (d : Charged H h b R E q (spent f x') (spent g j₁)) :
    Charged H h b R E (p++q) (spent f x) (spent g j₀) := by
  intro v hv
  obtain ⟨tiny,enough⟩ := k.capacity
  rw [zero_add] at tiny enough
  rcases prefix_or_prefix_of_prefix hv (prefix_append p q) with small|big
  · refine ⟨p,prefix_append ..,fun i hi => ?_,?_,?_⟩
    · rw [k.ahead hi]; exact Nat.zero_le _
    · omega
    · have l := small.length_le
      apply (spent_le g j₀ (show v.length ≤ r.length by omega)).trans
      apply bill.trans
      rw [length_append]
      have m : b ≤ vol H v + b*(bar h v+1) := by rw [mul_add,mul_one]; omega
      gcongr; omega
  · obtain ⟨w,rfl⟩ := big
    have hw := (prefix_append_right_inj _).mp hv
    by_cases he : w = []
    · subst w; simp only [append_nil]
      refine ⟨p,prefix_append ..,Ahead.refl _ _,Nat.le_add_right ..,?_⟩
      rw [len] at bill
      apply bill.trans
      rw [length_append]
      have m : b ≤ vol H p + b*(bar h p+1) := by rw [mul_add,mul_one]; omega
      gcongr; omega
    obtain ⟨u,hu,z,t,j⟩ := d w hw
    refine ⟨p++u,(prefix_append_right_inj _).mpr hu,z.prepend he p,?_,?_⟩
    · rw [vol_append,vol_append]; omega
    rw [length_append,← len,c.spend,length_append,a.spend,length_append,vol_append,bar_append]
    have l : R*b ≤ R*(vol H p + b * bar h p) := Nat.mul_le_mul_left _ enough
    simp only [Nat.mul_add,Nat.mul_one] at l j ⊢
    omega

theorem charge (hb : 0 < b) (start : X → Y) (φ : Tok V → Z)
    (slices : ∀ p : List (Tok V), Clip H h b 0 p → p.length ≤ d →
      ∀ x x', Segment f x p x' →
      Segment g (start x) (p.map φ) (start x') ∧
        spent g (start x) p.length ≤ spent f x p.length + (R*b+E*p.length))
    (hc : p = [] ∨ Capped h p) (hp : p.length ≤ d) (a : Plays f x p) :
    Plays g (start x) (p.map φ) ∧
    Charged H h b R E p (spent f x) (spent g (start x)) := by
  induction p using (measure (fun l : List (Tok V) => l.length)).wf.induction generalizing x with
  | _ p ih =>
    rcases hc with rfl|k
    · refine ⟨.nil _,fun y hy => ?_⟩
      obtain rfl := prefix_nil.mp hy
      exact ⟨[],nil_prefix,Ahead.refl _ _,Nat.le_add_right ..,Nat.zero_le _⟩
    obtain ⟨u,w,rfl,q,z⟩ := split_clip H k hb
    have ht : 0 < u.length := List.length_pos_iff.mpr q.nonempty
    rw [length_append] at hp
    obtain ⟨x',e,i⟩ := Segment.split a
    obtain ⟨j,t⟩ := slices u q (by omega) x x' e
    obtain ⟨c,l⟩ := ih w (by change w.length < (u++w).length; rw [length_append]; omega) z (by omega) i
    rw [List.map_append]
    exact ⟨j.tail c,Charged.append q e j (by simp) (by simpa using t) l⟩

end WLMI.Flow
