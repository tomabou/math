import FastLDMI.Odd.Group.Dyadic

/-!
# Elementary scans for a witness and a largest eligible row
-/

namespace FastLDMI.Odd.Group
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {S : Fin p → Flags d} {i j k : Fin p} {x : Fin d} {D : Flags d}
  {P : Problem K d p} {s : Seed} {bank : Bank}

def sample (D : Flags d) : List (Fin d) → Result (Option (Fin d))
  | [] => ⟨none,1+1+1⟩
  | i::xs =>
    let y := sample D xs
    ⟨if D i then some i else y.value,1+1+1+y.cost+2+1+1+1⟩

theorem sample_cost (D : Flags d) (xs : List (Fin d)) :
    (sample D xs).cost = 3+8*xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [sample,List.length_cons,ih]; omega

theorem sample_spec (D : Flags d) (xs : List (Fin d)) :
    (∀ i, (sample D xs).value = some i → i ∈ mask D) ∧
    ((sample D xs).value = none → ∀ i ∈ xs, i ∉ mask D) := by
  induction xs with
  | nil => simp [sample]
  | cons i xs ih =>
    by_cases h : D i
    · simp [sample,h]
    · simpa [sample,h] using ih

def highest (base : Fin p) (b : Flags p) : List (Fin p) → Result (Fin p)
  | [] => ⟨base,1+1+1⟩
  | i::xs =>
    let y := highest base b xs
    ⟨if b i && decide (y.value < i) then i else y.value,1+1+1+y.cost+2+1+1+1+1⟩

theorem highest_cost (i : Fin p) (b : Flags p) (xs : List (Fin p)) :
    (highest i b xs).cost = 3+9*xs.length := by
  induction xs with
  | nil => rfl
  | cons j xs ih => simp only [highest,List.length_cons,ih]; omega

structure Greatest (i : Fin p) (b : Flags p) (xs : List (Fin p)) (z : Fin p) : Prop where
  above : i ≤ z
  witness : z = i ∨ b z
  largest : ∀ j ∈ xs, b j → j ≤ z

theorem highest_spec (i : Fin p) (b : Flags p) (xs : List (Fin p)) :
    Greatest i b xs (highest i b xs).value := by
  induction xs with
  | nil => exact ⟨le_rfl,.inl rfl,by simp⟩
  | cons j xs ih =>
    rw [highest]
    dsimp only
    split
    · rename_i y
      simp only [Bool.and_eq_true,decide_eq_true_eq] at y
      refine ⟨ih.above.trans y.2.le,.inr y.1,fun k m u => ?_⟩
      rcases List.mem_cons.mp m with rfl|h
      · exact le_rfl
      · exact (ih.largest k h u).trans y.2.le
    · rename_i y
      simp only [Bool.and_eq_true,decide_eq_true_eq,not_and,not_lt] at y
      refine ⟨ih.above,ih.witness,fun k m u => ?_⟩
      rcases List.mem_cons.mp m with rfl|h
      · exact y u
      · exact ih.largest k h u

structure Info (d : ℕ) where
  anchor : Option (Fin d)
  band : ℕ

def info (D : Flags d) : Info d := ⟨(sample D (List.finRange d)).value,
  (level (mask D).card d).band⟩

def inspect (D : Flags d) : Result (Info d) :=
  let c := cardinal D
  let x := sample D (List.finRange d)
  let u := advance c.value (d+1)
  ⟨⟨x.value,u.value.band⟩,1+c.cost+2+x.cost+2+u.cost+1+2⟩

def infoCost (d : ℕ) := 1+loopCost d 4+2+(3+8*d)+2+(4+12*(d+1))+1+2

theorem inspect_eq (D : Flags d) : inspect D = ⟨info D,infoCost d⟩ := by
  simp only [inspect,cardinal_eq,sample_cost,advance_cost,List.length_finRange]
  rfl

theorem anchor_mem (e : (info D).anchor = some x) : x ∈ mask D :=
  (sample_spec D _).1 x e

theorem no_anchor (e : (info D).anchor = none) : mask D = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  exact fun i => (sample_spec D _).2 e i (by simp)

theorem info_ok (D : Flags d) : At (mask D).card d (level (mask D).card d) :=
  level_ok ((card_le_univ _).trans_eq (Fintype.card_fin _))

end
end FastLDMI.Odd.Group
