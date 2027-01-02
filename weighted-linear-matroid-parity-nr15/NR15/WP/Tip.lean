import NR15.WP.Latest

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

def Includes (p : Atlas R V A) (H : Finset ℕ) (s : ℕ → ℕ) (i j : ℕ) :=
  ∀ k ∈ H, s k = s i → p.key k = p.key j

theorem Includes.more (v : Includes p H s i j)
    (w : p.Next q) : Includes q H s i j := fun _ y h => w.link (v _ y h)

theorem Includes.alias (v : Includes p H s i j)
    (e : p.key j = p.key k) : Includes p H s i k := fun _ y h => (v _ y h).trans e

theorem Latest.agree (l : Latest (pane R mn mx) a s i u)
    (w : pane R mn mx ⊆ V) (m : ShowAt R d a) (v : Short R a mx)
    (y : Includes p (pane R mn mx) s i j) :
    ∀ k ∈ R, k ∉ (p.group j).part → cap (max mn u) d k = a k := by
  intro k hk nk
  unfold cap
  split
  · exact m _ hk
  next h =>
    by_cases t : k < mx
    · have z := max_le_iff.mp (le_of_not_gt h)
      have o := mem_pane.mpr ⟨hk,z.1,t⟩
      exact Eq.symm (by_contra fun f => nk (Atlas.mem_iff.mpr
        ⟨w o,y k o (l.upper k o z.2 f)⟩))
    exact (v k hk (le_of_not_gt t)).symm

theorem Short.cap (l : Short R a k) (u : ℕ) : Short R (WP.cap u a) k :=
  fun j hj t => by simp [WP.cap,l _ hj t]

theorem cap_short (a : Col F) (i : ℕ) : Short R (cap i a) i :=
  fun _ _ t => ite_eq_right (not_lt.mpr t)

theorem On.cap (l : On R a) (u : ℕ) : On R (WP.cap u a) :=
  fun j m => l j fun v => m (by simp [WP.cap,v])

theorem Only.trim (l : Only R γ a β) (u : ℕ) : Only R γ (WP.cap u a) β :=
  ⟨l.1.cap _, fun j hj w => l.2 _ hj fun v => w (by simp [WP.cap,v])⟩

theorem Latest.bounded (l : Latest (pane R mn mx) a s i u) (v : 0 < u) :
    mn < u ∧ u ≤ mx := by
  have q := (mem_pane.mp (l.found v).1).2
  omega

theorem EndAt.bounded (l : EndAt (pane R mn mx) a u) (v : 0 < u) :
    mn < u ∧ u ≤ mx := by
  have q := (mem_pane.mp (l.1 v).1).2
  omega

theorem Latest.tip (l : Latest (pane R mn mx) a s i u) :
    EndAt (pane R mn mx) (cap (max mn u) a) u := by
  constructor
  · intro t
    obtain ⟨j,y,_⟩ := l.found t
    exact ⟨j,by simpa [cap, show u-1 < max mn u by omega] using y⟩
  intro j hj t
  have e := (mem_pane.mp hj).2.1
  exact ite_eq_right (not_lt.mpr (max_le e t))

theorem EndAt.peak (l : EndAt (pane R mn mx) a u)
    (s : Short R a mx) (t : 0 < u) : Peak R a (u-1) := by
  obtain ⟨hi,y⟩ := l.1 t
  have e := (mem_pane.mp hi).2.1
  exact ⟨(mem_pane.mp hi).1,y,fun _ h k => l.small s _ h (by omega)⟩

theorem EndAt.absent (l : EndAt (pane R mn mx) a 0)
    (s : Short R a mx) : Short R a mn := by simpa using l.small s

theorem EndAt.drop (l : EndAt (pane R mn mx) a u) (s : Short R a mx)
    (z : mn < i) (v : u < i) : Short R a (i-1) :=
  (l.small s).up (by omega)

end NR15.WP
