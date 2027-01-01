import FastLDMI.Odd.Group.Rule

/-!
# Routing a result back to a request

The lookup scans only the compact indices to find the row.
For a well-formed grouped table the bounds check always succeeds.
-/

namespace FastLDMI.Odd.Group
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {S : Fin p → Flags d} {i j k : Fin p} {x : Fin d} {D : Flags d}
  {P : Problem K d p} {s : Seed} {bank : Bank}
variable {u M N α : ℕ} {gk : Kernels} {ε B C T H : ℝ}

def findRow (g : Fin m → Fin p) (j : Fin p) :=
  addUp (Bound.given m) fun i => ⟨if g i = j then i.val else 0,2+1+1+1+1⟩

theorem find_hit {g : Fin m → Fin p} (h : Function.Injective g) (i : Fin m) :
    findRow g (g i) = ⟨i.val,loopCost m 6⟩ := by
  simp only [findRow,addUp_uniform,total_eq]
  rw [sum_eq_single i]
  · simp
  · intro j _ e; simp [h.eq_iff,e]
  · simp

def Block.read (b : Block K d p) (i : Fin p) : Result (Fin d → K) :=
  let z := findRow b.selection.index i
  let y := tabulate (Bound.given d) fun j =>
    ⟨if h : z.value < b.selection.size then b.result ⟨z.value,h⟩ j else 0,2+1+1+1+5+1⟩
  ⟨y.value,2+1+z.cost+1+y.cost⟩

def readPrice (d p : ℕ) := 2+1+loopCost p 6+1+loopCost d 11

theorem Block.hit (b : Block K d p) (v : Function.Injective b.selection.index)
    (j : Fin b.selection.size) :
    b.read (b.selection.index j) = ⟨b.result j,readPrice d b.selection.size⟩ := by
  unfold read
  rw [find_hit v]
  simp only [tabulate_uniform,dif_pos j.isLt]
  rfl

def Ready (P : Problem K d p) (l : Fin p → Fin p) (y : Fin p → Block K d p) :=
  ∀ j, (y j).Good P l j

variable {l : Fin p → Fin p} {y : Fin p → Block K d p}

omit [Field K] in
theorem holds {b : Block K d p} (h : b.selection = rows l (l i)) :
    Function.Injective b.selection.index ∧ b.selection.size ≤ p ∧
      ∃ k, b.selection.index k = i := by
  rw [h]
  exact ⟨(compact_chosen _).injective,rows_le ..,row_present ..⟩

theorem Ready.read (h : Ready P l y) (i : Fin p) :
    ∃ k, (y (l i)).selection.index k = i ∧
      ((y (l i)).read i).value = (y (l i)).result k ∧
      ((y (l i)).read i).cost ≤ readPrice d p := by
  obtain ⟨v,e,k,t⟩ := holds (h (l i)).1
  have z := (y (l i)).hit v k
  rw [t] at z
  rw [z]
  refine ⟨k,t,rfl,?_⟩
  simp only [readPrice,loopCost]
  omega

def lookup (l : Fin p → Fin p) (y : Fin p → Block K d p) : Result (Rect K p d) :=
  let z := tabulate (Bound.given p) fun i =>
    let r := (y (l i)).read i
    ⟨r.value,2+2+1+r.cost⟩
  ⟨of z.value,z.cost⟩

def lookupPrice (d p : ℕ) := loopCost p (5+readPrice d p)

theorem Ready.correct (h : Ready P l y) :
    P.Gives (lookup l y).value ∧ (lookup l y).cost ≤ lookupPrice d p := by
  have c (i) : ((y (l i)).read i).cost ≤ readPrice d p := by
    obtain ⟨_,_,_,b⟩ := h.read i
    exact b
  have u := tabulate_spec (Bound.given p)
    (fun i => (⟨((y (l i)).read i).value,2+2+1+((y (l i)).read i).cost⟩ :
      Result (Fin d → K))) (T:=5+readPrice d p) (fun i => Nat.add_le_add_left (c i) _)
  simp only [lookup,u.1]
  refine ⟨fun i => ?_,u.2⟩
  obtain ⟨k,t,e,_⟩ := h.read i
  obtain ⟨z,a,b,n,j⟩ := (h (l i)).2 k
  change Border P.matrix (mask (P.sets ((y (l i)).selection.index k)))
    (P.rows ((y (l i)).selection.index k)) z a at b
  change (y (l i)).result k = response P.matrix (mask (P.sets ((y (l i)).selection.index k)))
    (P.rows ((y (l i)).selection.index k)) z a at j
  rw [t] at b j
  exact ⟨z,a,b,n,e.trans j⟩

end
end FastLDMI.Odd.Group
