import NR15.WP.Tip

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

/-- A local test either supplies a transit pivot, or produces a
residual supported on the preceding blocks. -/
def RankTest (R V : Finset ℕ) (mn : ℕ) (x d : Col F) (res : Bool) (i : ℕ) :=
  if res then Fork R V x d i ∧ mn ≤ i else Short R d mn

theorem separated (tp : EndAt (pane R mn mx) a k) (s : Short R a mx)
    (other : EndAt (pane R mn mx) b l) (r : Short R b mx)
    (v : pane R mn mx ⊆ V) (lt : l < k) :
    RankTest R V mn a b (decide (l ≠ 0)) (k-1) := by
  by_cases z : l = 0
  · subst l; exact other.absent r
  have kt := Nat.zero_lt_of_lt lt
  have h := v (tp.1 kt).1
  obtain ⟨row,left,q⟩ := tp.peak s kt
  have c := (tp.bounded kt).1
  have t := other.drop r c lt
  have e := other.1 (Nat.pos_of_ne_zero z)
  rw [RankTest,ite_eq_left (decide_eq_true z)]
  exact ⟨⟨fun _ hj m => ⟨q _ hj m,t _ hj m.le⟩,row,h,left,t _ row le_rfl,
    ⟨_,(mem_pane.mp e.1).1,e.2⟩⟩,by omega⟩

theorem ratio (p₁ : EndAt (pane R mn mx) a k) (v₁ : Short R a mx)
    (p₂ : EndAt (pane R mn mx) b k) (v₂ : Short R b mx)
    (v : pane R mn mx ⊆ V) (t : 0 < k)
    (x : EndAt (pane R mn mx) (a - (a (k-1) / b (k-1)) • b) l) :
    RankTest R V mn b (a - (a (k-1) / b (k-1)) • b) (decide (l ≠ 0)) (k-1) := by
  have z := v₁.sub v₂ (a (k-1) / b (k-1))
  apply separated p₂ v₂ x z v
  by_cases m : l = 0
  · omega
  obtain ⟨u,w⟩ := x.1 (Nat.pos_of_ne_zero m)
  by_contra! g
  apply w
  rcases g.eq_or_lt with rfl|g
  · simp [div_mul_cancel₀ _ (p₂.1 t).2]
  simp [p₁.2 _ u (by omega),p₂.2 _ u (by omega)]

def residue (a b : Col F) (t : F) := a - t • b

theorem divide_nonzero (p₁ : EndAt (pane R mn mx) a k)
    (p₂ : EndAt (pane R mn mx) b k) (t : 0 < k) :
    a (k-1) / b (k-1) ≠ 0 :=
  div_ne_zero (p₁.1 t).2 (p₂.1 t).2

theorem rank_separated (p₁ : EndAt (pane R mn mx) a k) (v₁ : Short R a mx)
    (p₂ : EndAt (pane R mn mx) b l) (v₂ : Short R b mx)
    (v : pane R mn mx ⊆ V) (t : k ≤ l) (m : k = 0 ∨ k ≠ l) :
    RankTest R V mn b (residue a b 0) (decide (k ≠ 0)) (l-1) := by
  simp only [residue,zero_smul,sub_zero]
  by_cases h : k = 0
  · subst k;exact p₁.absent v₁
  exact separated p₂ v₂ p₁ v₁ v (lt_of_le_of_ne t (m.resolve_left h))

theorem split_before (v : Short R a k) (t : Fork R V a b i) : i < k :=
  v.index t.row t.left

theorem rank_used (w : RankTest R V mn b (residue a b t) true i)
    (g : DP.Open R V A) (x : p.Agrees j a) (y : p.Agrees j b) : p.key i = p.key j := by
  obtain ⟨q,_⟩ := (show Fork R V b (residue a b t) i ∧ mn ≤ i from w)
  have z := y.force (x.sub y t) g q.row q.left q.right q.live
    (fun _ hr u => (q.ends _ hr u).2)
  exact (Atlas.mem_iff.mp z).2

end NR15.WP
