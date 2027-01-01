import FastLDMI.Window.Class.Label

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}

omit [Fintype V] in
theorem label_ok (p : l.Nodup) (t : l.Pairwise (fun x y => q x ≤ q y)) (init : V → Option V) :
    Classes q l (label q init l).value ∧ (label q init l).cost = 4+24*l.length := by
  induction l with
  | nil => exact ⟨by simp [Classes],rfl⟩
  | cons i l ih =>
    obtain ⟨m,n⟩ := List.nodup_cons.mp p
    obtain ⟨v,a⟩ := ih n (List.pairwise_cons.mp t).2
    have h := adjacent v t
    have e (j : V) (k : j ∈ l) :
        leader (label q init (i::l)).value j = leader (label q init l).value j := by
      have b : j ≠ i := fun y => m (y ▸ k)
      simp [label,leader,b]
    have g : leader (label q init (i::l)).value i = link q i l (label q init l).value := by
      simp [label,leader]
    refine ⟨⟨?_,?_⟩,by simp [label,steps,a];omega⟩
    · intro j k
      rcases List.mem_cons.mp k with rfl|b
      · exact (congrArg _ g).trans h.1
      rw [e _ b,v.1 _ b]
    intro j k p u r
    rcases List.mem_cons.mp k with rfl|b <;> rcases List.mem_cons.mp u with rfl|d
    · rfl
    · rw [g,e _ d,h.2 _ d r]
    · rw [g,e _ b,h.2 _ b r.symm]
    rw [e _ b,e _ d,v.2 _ b _ d r]

omit [Fintype V] [DecidableEq V] in
theorem Classes.eq {b : V → Option V} (p : Classes q l b) (u : i ∈ l) (v : j ∈ l) :
    leader b i = leader b j ↔ q i = q j :=
  ⟨fun h => by rw [← p.1 _ u,h,p.1 _ v],p.2 _ u _ v⟩

end
end FastLDMI.Gliding
