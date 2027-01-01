import FastLDMI.Window.Tourney.Inspect

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Tourney
open MM (Result)
open Arms.Dag (steps)
variable {V : Type} [DecidableEq V]
  {A B C : Finset (V × V)} {q : V → ℤ} {i j k : V}
  {s t : List V} {r h : V × V} {a b n d : ℕ}
  {u l : ℤ} {z : Option (V × V)} {g : V → V → Result ℤ}
variable {x y : Heap V}

variable {test : V × V → Result Bool}

def tariff (d b a : ℕ) := (200+250*d+b)*(a+1)

theorem terminal (d b a : ℕ) : 200+b ≤ tariff d b a := by
  unfold tariff
  rw [Nat.mul_succ]
  omega

theorem discover_ok (p : Cheap g) (k : ∀ r ∈ A, (test r).cost ≤ b)
    (h : Fit g d A x) (w : A.card ≤ n) :
    let y := discover g test u n x
    Frontier g test A u y.value ∧
      y.cost ≤ tariff d b (visited g A y.value).card := by
  induction n generalizing x A with
  | zero =>
    have y := card_eq_zero.mp (Nat.eq_zero_of_le_zero w)
    subst A
    exact ⟨⟨le_rfl,.inl rfl,by simp⟩,(show 4 ≤ 200+b by omega).trans (terminal ..)⟩
  | succ n ih =>
    rw [discover]
    cases f : peek x with
    | none =>
      have y := h.noMore f
      subst A
      exact ⟨⟨le_rfl,.inl rfl,by simp⟩,(show 10 ≤ 200+b by omega).trans (terminal ..)⟩
    | some r =>
      obtain ⟨e,t⟩ := h.smallest f
      have v := p r.1 r.2
      have r₁ := k _ e
      dsimp only
      split
      · rename_i a
        change u ≤ key g r at a
        refine ⟨⟨le_rfl,.inl rfl,?_⟩,le_trans ?_ (terminal ..)⟩
        · exact fun j s w => (w.not_ge (a.trans (t _ s))).elim
        dsimp only [steps,List.length_cons,List.length_nil];omega
      rename_i a
      have p₀ : key g r < u := lt_of_not_ge a
      split
      · rename_i q
        refine ⟨⟨p₀.le,.inr ⟨r,e,rfl,q⟩,?_⟩,le_trans ?_ (terminal ..)⟩
        · exact fun j s w => (w.not_ge (t _ s)).elim
        dsimp only [steps,List.length_cons,List.length_nil];omega
      rename_i q
      obtain ⟨u₀,v₀⟩ := pop_ok p h f
      obtain ⟨l₀,r₀⟩ := ih (fun j m => k _ (mem_erase.mp m).2) u₀
        (by have := card_erase_add_one e;omega)
      have u₁ := l₀.lower p₀.le (fun j m => t _ (mem_erase.mp m).2)
      have c₀ := count e u₁
      refine ⟨l₀.restore (Bool.eq_false_iff.mpr q),?_⟩
      dsimp only [steps,List.length_cons,List.length_nil]
      rw [← c₀,tariff,Nat.mul_succ]
      unfold tariff at r₀
      omega

end Tourney

end
end FastLDMI.Gliding
