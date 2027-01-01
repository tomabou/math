import FastLDMI.Execution.Direct.Network

/-! # Inverting each sequencing rule, including the unsuccessful case -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires.Direct
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

variable {x : A} {y : B} {l : Script X}

theorem seq_iff (p : Line k A C) (q : Line k C B) :
    (p.seq q).Fires x y l ↔
      ∃ w u v, p.Fires x w u ∧ q.Fires w y v ∧ l = u ++ v := by
  constructor
  · intro h
    rw [Line.Fires,Line.run] at h
    cases a : p.run x with
    | none => simp [a] at h
    | some u =>
      obtain ⟨w,u⟩ := u
      cases b : q.run w with
      | none => simp [a,b] at h
      | some v =>
        obtain ⟨z,v⟩ := v
        simp [a,b] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨w,u,v,a,b,rfl⟩
  · rintro ⟨_,_,_,a,b,rfl⟩
    exact a.seq b

theorem both_iff (p : Line k A B) (q : Line k A C) {z : B × C} :
    (p.both q).Fires x z l ↔
      ∃ u v, p.Fires x z.1 u ∧ q.Fires x z.2 v ∧ l = u ++ v := by
  constructor
  · intro h
    rw [Line.Fires,Line.run] at h
    cases a : p.run x with
    | none => simp [a] at h
    | some u =>
      obtain ⟨w,u⟩ := u
      cases b : q.run x with
      | none => simp [a,b] at h
      | some v =>
        obtain ⟨r,v⟩ := v
        simp [a,b] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨u,v,a,b,rfl⟩
  · rintro ⟨_,_,a,b,rfl⟩
    exact a.both b

theorem frame_iff (p : Line k A B) (a b : List Marker) :
    (p.frame a b).Fires x y l ↔ ∃ u, p.Fires x y u ∧ l = mark a ++ u ++ mark b := by
  constructor
  · intro h
    rw [Line.Fires,Line.run] at h
    cases e : p.run x with
    | none => simp [e] at h
    | some u =>
      obtain ⟨w,u⟩ := u
      simp only [e,Option.bind_eq_bind,Option.bind_some,pure,Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨u,e,rfl⟩
  · rintro ⟨_,h,rfl⟩
    exact h.frame a b

end
end FastLDMI.Wires.Direct
