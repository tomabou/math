import NR15.Line.Model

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

open Back
namespace Line
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}


/-- No higher-level name is allocated by a subcall. -/
structure Seal (k : ℕ) (p q : Atlas R V A) : Prop where
  next : p.Next q
  keep : ∀ i, k ≤ i → p.Fresh i → q.Fresh i

/-- A transition at a parent can be pushed down to a lower state. -/
structure Apart (k : ℕ) (p q : Atlas R V A) : Prop where
  next : p.Next q
  keep : ∀ i, i < k → p.Fresh i → q.Fresh i

theorem Seal.refl (k : ℕ) (p : Atlas R V A) : Seal k p p :=
  ⟨.refl p,fun _ _ => id⟩

theorem Apart.refl (k : ℕ) (p : Atlas R V A) : Apart k p p :=
  ⟨.refl p,fun _ _ => id⟩

theorem Seal.trans (e : Seal k p q) (v : Seal k q o) : Seal k p o :=
  ⟨e.next.trans v.next,fun i h x => v.keep i h (e.keep i h x)⟩

theorem Apart.trans (e : Apart k p q) (v : Apart k q o) : Apart k p o :=
  ⟨e.next.trans v.next,fun i h x => v.keep i h (e.keep i h x)⟩

theorem Seal.up (e : Seal k p q) (v : k ≤ l) : Seal l p q :=
  ⟨e.next,fun i h => e.keep i (v.trans h)⟩

theorem Apart.down (e : Apart k p q) (v : l ≤ k) : Apart l p q :=
  ⟨e.next,fun i h => e.keep i (h.trans_le v)⟩

theorem active_key (v : p.Agrees i a) (w : Present R a) : ¬p.Fresh i := by
  rintro ⟨_,u,t⟩
  obtain ⟨x,h⟩ := v
  obtain ⟨j,m,k⟩ := w
  exact k (by rw [h j m (by simp [u]),t]; simp)

theorem retained (v : p.Weld q i j) (w : ¬p.Fresh i) (y : ¬p.Fresh j)
    (u : p.Fresh k) : q.Fresh k :=
  v.archived u (fun l => w (l ▸ u)) (fun l => y (l ▸ u))

theorem connected (v : p.Weld q i j) (w : p.Agrees i a) (y : p.Agrees j a)
    (l : Present R a) (k) : Seal k p q ∧ Apart k p q := by
  exact ⟨⟨v.1,fun _ _ => retained v (active_key w l) (active_key y l)⟩,
    ⟨v.1,fun _ _ => retained v (active_key w l) (active_key y l)⟩⟩

theorem activate (x : p.Fresh i) (a : Col F) (l : k ≤ i) (h : i < m) :
    ∃ q, Seal m p q ∧ Apart k p q ∧ q.key = p.key ∧ q.Agrees i a ∧
      ∀ j, j ≠ i → p.Fresh j → q.Fresh j := by
  obtain ⟨q,v,t,u,w⟩ := x.empty a
  have e (j) (s : j ≠ i) (g : p.Fresh j) : q.Fresh j := by
    refine ⟨?_,?_⟩
    · rw [t];exact g.1
    rw [w _ s];exact g.2
  exact ⟨q,⟨v,fun j r => e j (by omega)⟩,⟨v,fun j r => e j (by omega)⟩,t,u,e⟩

end Line
end NR15.WP
