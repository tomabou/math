import FastLDMI.Audit.Field.Line

/-! Only the ambient width and the length returned by the paid
compaction are used in a selected pivot call. -/
namespace FastLDMI.Audit.FieldCheck
open MM MM.Schur

variable {F : Type} [Field F] [DecidableEq F] {D : ℕ → Prop} {m k : ℕ}

theorem parts (u : D m) (v : D k) : ready D (prepare (F := F) (m := m) (k := k)) := by
  apply ready.pair
  · refine ⟨rfl,v,rfl,v,rfl,?_⟩
    repeat' first | rfl | constructor
  apply ready.pair
  · refine ⟨rfl,u,rfl,v,rfl,?_⟩
    repeat' first | rfl | constructor
  · refine ⟨rfl,v,rfl,u,rfl,?_⟩
    repeat' first | rfl | constructor

theorem complete (u : D m) (v : D k) (e : k ≤ m) : line D (finish (F := F) e) := by
  refine ⟨ready.snd.right.right.left.right.pipe (ready.all v),
    ⟨ready.fst,⟨⟨ready.snd.left.right.left,
      ⟨⟨ready.snd.right.left,ready.snd.left.right.right⟩,u,v,u,v⟩⟩,u,u,u,v⟩⟩,ready.plus u⟩

theorem selected_ok (u : D m) (v : D k) (e : k ≤ m) : line D (selected (F := F) e) :=
  ⟨⟨⟨ready.fst,parts u v⟩,ready.fst,ready.snd,ready.snd.left,v⟩,complete u v e⟩

variable {z : F → Bool}

def pivot (z : F → Bool) (s : Seed) (d : Bank) (b : Flags m) (x : Sq F m) :
    Result (Bool × Sq F m) :=
  let u := compact b
  let y := steps z s d (selected (compact_chosen b).le) (x,u.value.index)
  ⟨y.value,u.cost+1+2+2+1+y.cost⟩

theorem compressed_exact (u : ∀ x, z x = true ↔ x = 0)
    (s : Seed) (d : Bank) (b : Flags m) (x : Sq F m) :
    pivot z s d b x = compressed s d b x := by
  let D := fun i => i = m ∨ i = (compact b).value.size
  have e := selected_ok (F := F) (D := D) (Or.inl rfl) (Or.inr rfl) (compact_chosen b).le
  simp only [pivot,compressed,steps_exact u s d e]

end FastLDMI.Audit.FieldCheck
