import FastLDMI.Global.Delivery.Cap

/-! # All source counts and dyadic label bounds -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}

theorem source_width (s : Stage V K) (A : Matrix V W K) :
    (s.emit A).length ≤ s.width := by
  simp only [Stage.emit,List.length_map,Stage.width]
  omega

theorem bucket_width (h : Cheap γ S s) (A : Matrix V W K) (g : Tag) :
    (clip (s.emit A) g).length ≤ γ*g.1 := by
  apply le_trans _ (h.count g.1)
  rw [clip,Stage.emit,List.filter_map,List.length_map]
  clear h
  induction s.bands with
  | nil => exact le_rfl
  | cons d l ih =>
    rw [List.filter_cons,List.filter_cons]
    split
    · rename_i p
      have z : d.bucket == g.1 := beq_iff_eq.mpr
        (congrArg Prod.fst (show key d = g from beq_iff_eq.mp p))
      rw [if_pos z,List.length_cons,List.length_cons]
      exact Nat.succ_le_succ ih
    split
    · exact ih.trans (Nat.le_succ _)
    exact ih

theorem mass_width (l : Pack V K) (A : Matrix V W K) :
    (generated l A).length ≤ mass l := by
  induction l generalizing A with
  | nil => exact le_rfl
  | cons s l ih =>
    rw [generated,List.length_append]
    exact Nat.add_le_add (source_width ..) (ih _)

theorem bucket_count (h : Suitable M R γ S l) (A : Matrix V W K) (g : Tag) :
    (clip (generated l A) g).length ≤ γ*(R+11)*(M*g.1) := by
  have s := h.cheap
  suffices (clip (generated l A) g).length ≤ l.length * (γ*g.1) by
    exact this.trans ((Nat.mul_le_mul_right _ (h.few.trans (Nat.mul_le_mul_right M
      (Nat.le_add_right R 11)))).trans_eq (by ring))
  clear h
  induction l generalizing A with
  | nil => simp [generated,clip]
  | cons t l ih =>
    rw [generated,clip,List.filter_append,List.length_append,List.length_cons,Nat.succ_mul,
      add_comm (l.length * _)]
    exact Nat.add_le_add (bucket_width (s t List.mem_cons_self) A g)
      (ih _ (fun _ a => s _ (List.mem_cons_of_mem _ a)))

def Tagged (S : Finset ℕ) (P : List (Shot V W K)) :=
  ∀ x ∈ P, x.1.bucket ∈ S

theorem tagged (h : Suitable M R γ S l) (A : Matrix V W K) : Tagged S (generated l A) := by
  have s := h.cheap
  clear h
  induction l generalizing A with
  | nil => simp [Tagged,generated]
  | cons t l ih =>
    intro x p
    rw [generated] at p
    rcases List.mem_append.mp p with m|m
    · obtain ⟨d,q,rfl⟩ := List.mem_map.mp m
      exact (s t List.mem_cons_self).labels d q
    exact ih _ (fun _ q => s _ (List.mem_cons_of_mem _ q)) x m

end
end FastLDMI.Global.Delivery
