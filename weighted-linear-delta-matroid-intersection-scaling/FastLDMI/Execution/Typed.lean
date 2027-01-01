import FastLDMI.DTree.Records
import FastLDMI.DTree.Sizes

/-!
# Arrays whose default values are never read

For heterogeneous arrays it is convenient in specifications to put the
desired answer in the default field. Here an uninitialized array has
no such field. Each cell starts out blank and receives just one store.
The comparison with the main implementation includes the entire clock.
-/

namespace FastLDMI.DTree
open MM Arms.Dag
noncomputable section

namespace Index

variable {I : Type} [DecidableEq I] {A : I → Type}

def freshSlots (w : Index I) (p : ∀ i, Result (A i)) :
    Result (∀ i, Option (A i)) :=
  w.typed (fun _ => none) fun i =>
    let r := p i
    ⟨Option.some r.value, r.cost⟩

/-- Every slot is addressed once and the number of steps includes the
calls that produced each of the stored values. -/
theorem fresh_exact [Fintype I] (w : Index I) (p : ∀ i, Result (A i)) :
    w.freshSlots p = ⟨fun i => Option.some (p i).value,9 + 13*w.len + ∑ i, (p i).cost⟩ ∧
    ∀ i, w.list.count i = 1 := by
  constructor
  · obtain ⟨v,c⟩ := w.typed_ok (A := fun i => Option (A i)) (fun _ => none)
      (fun i => ⟨Option.some (p i).value,(p i).cost⟩) _ (fun _ => rfl)
    unfold freshSlots
    rw [← v,← c]
  · intro i
    exact List.count_eq_one_of_mem w.nodup (w.contains i)

/-- The non-evaluation of the initial array is uniform in that array. -/
theorem typed_fresh [Fintype I] (w : Index I) (p : ∀ i, Result (A i))
    (init : ∀ i, A i) :
    w.freshSlots p =
      let z := w.typed init p
      ⟨fun i => Option.some (z.value i),z.cost⟩ := by
  rw [(w.fresh_exact p).1]
  obtain ⟨v,c⟩ := w.typed_ok init p _ (fun _ => rfl)
  simp only [v,c]

variable {X : Type}

/-- Uniform arrays have a shorter loop but obey the same store rule. -/
def freshUniform (w : Index I) (p : I → Result X) : Result (I → Option X) :=
  w.fill none fun i =>
    let z := p i
    ⟨Option.some z.value,z.cost⟩

theorem fill_fresh [Fintype I] (w : Index I) (p : I → Result X) (init : X) :
    w.freshUniform p =
      let z := w.fill init p
      ⟨fun i => Option.some (z.value i),z.cost⟩ := by
  let f (i : I) : Result (Option X) := ⟨Option.some (p i).value,(p i).cost⟩
  let k := ∑ i, (p i).cost
  have b : ∀ i, (p i).cost ≤ k := fun i =>
    Finset.single_le_sum (s := Finset.univ) (f := fun i => (p i).cost)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have x := (w.fill_spec init p _ (fun _ => rfl) b).1
  have y := (w.fill_spec none f _ (fun _ => rfl) b).1
  change w.fill none f = _
  change (⟨(w.fill none f).value,(w.fill none f).cost⟩ : Result (I → Option X)) = _
  rw [y,w.cost]
  simp only [x,w.cost,f]

end Index

variable {I V W : Type} [DecidableEq I] [DecidableEq V]

theorem fresh_rows [Fintype I] (u : Index I) (v : Index V) (g : V → I) :
    u.freshSlots (sectionList v g) =
      let z := rows u v g
      ⟨fun i => Option.some (z.value i),z.cost⟩ :=
  u.typed_fresh _ _

theorem Registry.fresh_build [Fintype W] (v : Index W)
    (g ρ : W → V) (φ : V → ℕ) (t : ℕ) :
    let u := v.labels g
    let d := u.value.freshSlots (Registry.part v g ρ φ t)
    let z := Registry.build v g ρ φ t
    d.value = (fun i => Option.some (z.value.items i)) ∧
      z.cost = u.cost + d.cost + 16 := by
  let f := Registry.part v g ρ φ t
  have a := (v.labels g).value.typed_fresh f (fun i => (f i).value)
  dsimp only
  rw [a]
  exact ⟨rfl,rfl⟩

end
end FastLDMI.DTree
