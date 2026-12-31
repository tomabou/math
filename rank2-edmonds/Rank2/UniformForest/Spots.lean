import Rank2.UniformForest.Refresh
import Rank2.UniformForest.Prepare
import Rank2.UniformForest.Sweep

/-! Extend the protected pointers and compare the two activation sets.
The branch does not call decidability of equality of finite functions. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

namespace Activation
variable {E : Support m} {s : Pointers E p} {e : Fin n → Fin p}
    {D : Sheet m}

def every (f : Fin m → Run Bool) : Run Bool :=
  sweep (fun i acc => let r := f i; ⟨acc && r.val, r.work+2, r.peak⟩) true

theorem every_ok {f : Fin m → Run Bool} {P : Fin m → Prop}
    (hf : ∀ i, Post (f i) w 0 (fun z => z=true ↔ P i)) :
    Post (every f) (sweepW m (w+2)) 0 (fun z => z=true ↔ ∀ i, P i) := by
  let Q : ℕ → Bool → Prop := fun j a => a=true ↔ ∀ i : Fin m, i.val<j → P i
  have ht : Post (every f) (sweepW m (w+2)) 0 (Q m) := by
    apply sweep_ok (P:=Q)
    · simp [Q]
    intro i a h
    refine ⟨?_, Nat.add_le_add_right (hf i).work _, (hf i).peak⟩
    simp only [Q,Bool.and_eq_true,h,(hf i).val]
    constructor
    · rintro ⟨h,h'⟩ j hj
      by_cases he : i=j
      · exact he ▸ h'
      · exact h j (by have : i.val≠j.val := mt Fin.ext he;omega)
    · intro h
      exact ⟨fun j hj => h j (by omega),h i (by omega)⟩
  simpa [Q] using ht

structure Spots (m p : ℕ) where
  data : Option (Window m p)

namespace Spots

def read (a : Spots m p) (i : Fin m) := a.data.bind fun t => t.get i

def Model (a : Spots m p) (s : Pointers E p) :=
  ∀ i, a.read i = if h : E i = true then some (s.spot i h) else none

theorem blank (s : Pointers (fun _ : Fin m => false) p) :
    Model ⟨none⟩ s := by simp [Model,read]

def post (a : Spots m p) (e : Fin n → Fin p) (f : Window m n) (i : Fin m) :
    Run (Option (Fin 2 × Fin p)) :=
  .step (match a.read i with
    | some v => some v
    | none => (f.get i).map (fun z => (z.1,e z.2))) 20

variable {a : Spots m p} {f : Window m n}

theorem post_ok (ha : Model a s) (e : Fin n → Fin p) (f : Window m n) (i : Fin m) :
    Post (a.post e f i) 20 0 (fun t =>
      let L := Expansion.extend s e f.get
      t = if h : L.region i = true then some (L.pins.spot i h) else none) := by
  refine ⟨?_,le_rfl,le_rfl⟩
  unfold post
  rw [ha i]
  by_cases h : E i = true
  · simp [h,Expansion.extend,Expansion.scan,Run.step]
  · cases hg : f.get i <;> simp [h,hg,Expansion.extend,Expansion.scan,Run.step]

end Spots

end Activation
end Rank2.UniformForest
