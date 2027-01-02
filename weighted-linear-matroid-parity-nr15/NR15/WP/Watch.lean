import NR15.WP.Clear

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Atlas
variable {p q o : Atlas R V A}

abbrev Paint (F : Type) := Mem (Ref F) × Mem Bool

def tint (j k : ℕ) (keep go : Bool) (d : Paint F) : Paint F :=
  (if go then store d.1 k (direct F j) else d.1,store d.2 j (keep || go))

def watch (A : Columns F) (s : ℕ → ℕ) (v : Mem Bool) (m : Flags F) (n : ℕ) :
    ℕ → Paint F
  | 0 => (m.1.1,fun _ => false)
  | i+1 =>
    let d := watch A s v m n i
    let j := n-(i+1)
    let z := decide (readAt A (d.1 (s j)) j ≠ 0)
    tint j (s j) (decide (m.1.2 (s j) < m.2 j)) (v j && z) d

def cursor (A : Columns F) (s : ℕ → ℕ) (v : Mem Bool) (m : Flags F) (n k j : ℕ) :=
  (watch A s v m n (n-j)).1 k

def dot (A : Columns F) (s : ℕ → ℕ) (v : Mem Bool) (m : Flags F) (n j : ℕ) :=
  decide (readAt A (cursor A s v m n (s j) (j+1)) j ≠ 0)

variable {f : Mem Bool} {m₀ : Flags F}
def Mask (V : Finset ℕ) (v : Mem Bool) := ∀ i, v i = true ↔ i ∈ V

theorem watch_step (A : Columns F) (s : ℕ → ℕ) (f : Mem Bool) (m : Flags F) (hi : i < n) :
    watch A s f m n (n-i) = tint i (s i) (decide (m.1.2 (s i) < m.2 i))
      (f i && dot A s f m n i) (watch A s f m n (n-(i+1))) := by
  rw [show n-i = n-(i+1)+1 by omega,watch,show n-(n-(i+1)+1) = i by omega]
  rfl

theorem piece (u : Mask V f) (p : Atlas R V A) (m : Flags F) (k n : ℕ) :
    Sweep (p.group k).part A n (cursor A p.key f m n (p.key k))
      (dot A p.key f m n) := by
  constructor
  · intro i hi v
    simp only [dot,(mem_iff.mp v).2,decide_eq_true_eq]
  intro i hi
  change (watch _ _ _ _ _ _).1 _ = _
  rw [watch_step _ _ _ _ hi]
  by_cases h : p.key k = p.key i
  · simp [tint,mem_iff,h,u i,cursor,ite_apply]
  simp [tint,mem_iff,Ne.symm h,store_other _ _ h,cursor,ite_apply]

theorem saved (u : i < n) :
    (watch A s f m₀ n n).2 i =
      (decide (m₀.1.2 (s i) < m₀.2 i) || (f i && dot A s f m₀ n i)) := by
  suffices ∀ k, n-i ≤ k → k ≤ n → (watch A s f m₀ n k).2 i =
      (watch A s f m₀ n (n-i)).2 i by
    rw [this n (Nat.sub_le ..) le_rfl,watch_step _ _ _ _ u];simp [tint]
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro h l
    rcases h.eq_or_lt with e|e
    · rw [e]
    rw [watch]
    simp only [tint,store_other _ _ (show i ≠ n-(k+1) by omega)]
    exact ih (by omega) (by omega)

variable {L : List (Action F)}

theorem Points.answer (w : p.Points L P) (g : DP.Open R V A)
    (lt : ∀ i ∈ V, i < n) (u : Mask V f) (v : i ∈ V) :
    (watch A p.key f (flagsFor p.key L) n n).2 i = true ↔ i ∈ P := by
  let t := flagsFor p.key L
  have y : i ∈ (p.group i).part := mem_iff.mpr ⟨v,rfl⟩
  obtain ⟨Q,a,eq⟩ := w i
  have z := piece u p t i n
  have q : ∀ j ∈ (p.group i).part, n ≤ j →
      readAt A (target p.key L (p.key i)) j = 0 :=
    fun j hj le => False.elim ((lt j ((p.group i).sub hj)).not_ge le)
  have b := Sweep.resolve g (p.group i).rows (p.group i).sub z a
    (by simp [t,cursor,watch,flags_target]) q i y (lt i v)
  rw [saved (lt i v),eq _ y,b]
  simp [flags_mark,(u i).mpr v,t]

end Atlas
end NR15.WP
