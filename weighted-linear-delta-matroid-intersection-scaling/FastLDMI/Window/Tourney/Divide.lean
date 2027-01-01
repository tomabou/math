import FastLDMI.Window.Tourney.Build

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

variable {s₀ t₀ : List V}

theorem build_ok (q : V → ℤ) (p : Cheap g) (e : s.Nodup) (u₀ : t.Nodup)
    (u₁ : ∀ j ∈ t, Ordered g j s)
    (r₀ : t.length = n) (b₀ : n < a) (h₀ : n ≤ 2^d) :
    let y := build g a n (rows q s t)
    Fit g d (pile q s t) y.value ∧ y.cost ≤ 10 + 200*d*n := by
  induction a generalizing n t d with
  | zero => omega
  | succ a ih =>
    rw [build]
    split
    · exact ⟨start e u₁ (by omega) _,Nat.le_add_right _ _⟩
    rename_i h
    cases d with
    | zero => simp at h₀;omega
    | succ d =>
      rw [pow_succ] at h₀
      have v₀ : (t.take (n/2)).length = n/2 := by rw [List.length_take,r₀];omega
      have v₁ : (t.drop (n/2)).length = n-n/2 := by rw [List.length_drop,r₀]
      have k : (t.take (n/2) ++ t.drop (n/2)).Nodup := by rw [List.take_append_drop];exact u₀
      obtain ⟨i,j,-⟩ := List.nodup_append.mp k
      obtain ⟨x₀,x₁⟩ := ih i (fun _ h => u₁ _ (List.mem_of_mem_take h)) v₀ (d:=d)
        (by omega) (by omega)
      obtain ⟨y₀,y₁⟩ := ih j (fun _ h => u₁ _ (List.mem_of_mem_drop h)) v₁ (d:=d)
        (by omega) (by omega)
      obtain ⟨f,w⟩ := join_ok p x₀ y₀ (separate q s (n/2) u₀)
      rw [whole] at f
      obtain ⟨u,v⟩ := DTree.Match.cutAt_ok (n/2) (rows q s t)
      have z : (rows q s t).take (n/2) = rows q s (t.take (n/2)) := List.map_take.symm
      have t₀ : (rows q s t).drop (n/2) = rows q s (t.drop (n/2)) := List.map_drop.symm
      simp only [u,z,t₀]
      exact ⟨f,charges v x₁ y₁ w (by omega)⟩

end Tourney

end
end FastLDMI.Gliding
