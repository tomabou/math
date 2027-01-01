import FastLDMI.Odd.Group.Scans

/-!
# A representative of each chain

After ordering by size, find the last row in the same size
class which contains the chosen axis. Empty sets keep their
own index. The laminar property makes this one bit sufficient.
-/

namespace FastLDMI.Odd.Group
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {S : Fin p → Flags d} {i j k : Fin p} {x : Fin d} {D : Flags d}
  {P : Problem K d p} {s : Seed} {bank : Bank}

def accepts (S : Fin p → Flags d) (a : Fin p → Info d) (i j : Fin p) : Bool :=
  decide ((a j).band = (a i).band) && match (a i).anchor with
    | none => false
    | some x => S j x

def leader (S : Fin p → Flags d) (i : Fin p) :=
  (highest i (accepts S (info ∘ S) i) (List.finRange p)).value

def compute (S : Fin p → Flags d) (a : Fin p → Info d) (i : Fin p) :=
  let q := tabulate (Bound.given p) fun j =>
    ⟨accepts S a i j,3+3+1+1+3+1+1+5⟩
  let z := highest i q.value (List.finRange p)
  (⟨z.value,1+q.cost+2+z.cost⟩ : Result (Fin p))

def computeCost (p : ℕ) := 1+loopCost p 18+2+(3+9*p)

theorem compute_eq (S : Fin p → Flags d) (i : Fin p) :
    compute S (info ∘ S) i = ⟨leader S i,computeCost p⟩ := by
  simp only [compute,tabulate_uniform,highest_cost,List.length_finRange]
  rfl

def allLeaders (S : Fin p → Flags d) :=
  let a := tabulate (Bound.given p) fun i =>
    let u := inspect (S i)
    ⟨u.value,2+1+u.cost⟩
  let y := tabulate (Bound.given p) fun i => compute S a.value i
  (⟨y.value,1+a.cost+1+y.cost⟩ : Result (Fin p → Fin p))

def leaderCost (d p : ℕ) := 1+loopCost p (3+infoCost d)+1+loopCost p (computeCost p)

theorem leaders_eq (S : Fin p → Flags d) : allLeaders S = ⟨leader S,leaderCost d p⟩ := by
  simp only [allLeaders,inspect_eq,tabulate_uniform]
  change Result.mk (tabulate (Bound.given p) (compute S (info ∘ S))).value
    (1+loopCost p (3+infoCost d)+1+(tabulate (Bound.given p) (compute S (info ∘ S))).cost) = _
  simp only [show compute S (info ∘ S) = fun i => ⟨leader S i,computeCost p⟩ from
    funext (compute_eq S),tabulate_uniform]
  rfl

theorem greatest (S : Fin p → Flags d) (i : Fin p) :
    Greatest i (accepts S (info ∘ S) i) (List.finRange p) (leader S i) :=
  highest_spec .. 

abbrev band (D : Flags d) := (info D).band

theorem accepts_iff :
    accepts S (info ∘ S) i j ↔ band (S j) = band (S i) ∧
    ∃ x, (info (S i)).anchor = some x ∧ x ∈ mask (S j) := by
  cases e : (info (S i)).anchor <;> simp [accepts,e,band]

theorem same_band (S : Fin p → Flags d) (i : Fin p) :
    band (S (leader S i)) = band (S i) := by
  rcases (greatest S i).witness with e|e
  · rw [e]
  · exact (accepts_iff.mp e).1

def Ordered (S : Fin p → Flags d) :=
  ∀ i j, i ≤ j → mask (S i) ⊆ mask (S j) ∨ Disjoint (mask (S i)) (mask (S j))

theorem Ordered.contains (o : Ordered S) (i : Fin p) :
    mask (S i) ⊆ mask (S (leader S i)) := by
  rcases (greatest S i).witness with e|e
  · rw [e]
  obtain ⟨_,x,y,t⟩ := accepts_iff.mp e
  exact (o _ _ (greatest S i).above).resolve_right
    (fun a => disjoint_left.mp a (anchor_mem y) t)

theorem Ordered.chain (o : Ordered S) (a : leader S i = k) (b : leader S j = k)
    (l : i ≤ j) : mask (S i) ⊆ mask (S j) := by
  rcases o _ _ l with u|u
  · exact u
  have y := o.contains i
  have z := o.contains j
  have f := same_band S i
  have g := same_band S j
  rw [a] at y f
  rw [b] at z g
  have d₀ : (mask (S i)).card + (mask (S j)).card ≤ (mask (S k)).card := by
    rw [← card_union_of_disjoint u]
    exact card_le_card (union_subset y z)
  have hi : 2^band (S i) ≤ 2*(mask (S i)).card ∨ band (S i) = 0 := (info_ok (S i)).low
  have hj : 2^band (S j) ≤ 2*(mask (S j)).card ∨ band (S j) = 0 := (info_ok (S j)).low
  have hk : (mask (S k)).card < 2^band (S k) := (info_ok (S k)).high
  rw [← f] at hi
  rw [← g] at hj
  have t : band (S k) = 0 := by omega
  rw [t,pow_zero] at hk
  rw [card_eq_zero.mp (show (mask (S i)).card = 0 by omega)]
  exact empty_subset _

end
end FastLDMI.Odd.Group
