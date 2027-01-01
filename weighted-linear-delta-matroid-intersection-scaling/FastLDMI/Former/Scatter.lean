import FastLDMI.Former.Loop

/-! # Adding a scaled row by traversing its declared support -/
open Matrix Finset LDMI
namespace FastLDMI.Former
open Polar Arbor Unroll Replay Response MM MM.Schur Pulse Redo
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] {k n H : ℕ}
  {s : Fin k → Event V K} {a : Fin k → List V} {P : Input V K} {D : Finset V}

def plusAt (c : K) (z : V → K) (i : V) (y : V → K) := do
  let x ← read y i
  let w ← read z i
  let u ← fmul c w
  let v ← fadd x u
  put y i v

def addRow (l : List V) (c : K) (z y : V → K) :=
  roll l ref y (plusAt c z)

theorem addRow_time (l : List V) (c : K) (z y : V → K) :
    (addRow l c z y).time ≤ 3+l.length*27 :=
  roll_le (n:=1) (m:=20) l y (plusAt c z) (fun _ => le_rfl) (fun _ _ => le_rfl)

theorem addRow_val (l : List V) (c : K) (z y : V → K) (b : l.Nodup) (j : V) :
    (addRow l c z y).val j = y j + if j ∈ l then c * z j else 0 := by
  rw [addRow,roll_val]
  simp only [ref_val]
  induction l with
  | nil => simp
  | cons i r ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp b
    simp only [List.foldr_cons]
    change Function.update (_ : V → K) i (_ + c * z i) j = _
    by_cases e : j = i
    · subst j
      simp only [Function.update_self,Pulse.read,ih q]
      simp [p]
    rw [Function.update_of_ne e,ih q]
    simp [e]

theorem addRow_get [Fintype V] (w : Path P D s) (d : Catalog s a) (i : Fin k)
    (c : K) (y : V → K) (j : V) :
    (addRow (a i) c (delta w i) y).val j = y j + c * delta w i j := by
  rw [addRow_val _ _ _ _ (d.unique i)]
  have e : j ∈ a i ↔ j ∈ (s i).scope := by rw [← d.exact,List.mem_toFinset]
  simp only [e]
  split
  · rfl
  rw [delta_support w i j ‹_›,mul_zero]

theorem earlier_support [Fintype V] (w : Path P D s) (i j : Fin k)
    (b : earlier s i j ≠ 0) : j < i ∧ (s j).hub ∈ (s i).scope := by
  by_cases h : j < i
  · refine ⟨h,?_⟩
    by_contra t
    have e : (s j).hub ≠ (s i).hub := fun e => t (e.symm ▸ (w.step i).hub)
    have z : (s i).row (s j).hub = 0 := by
      by_contra f
      exact t ((w.step i).mask f)
    exact b (by simp [earlier,rho,Star.unitVec,h,e,z])
  exact (b (by simp [earlier,h])).elim

end
end FastLDMI.Former
