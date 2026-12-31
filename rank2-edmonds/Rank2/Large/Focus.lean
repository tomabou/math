import Rank2.Large.Bridge

/-! A failing local test is followed back through preceding levels.
Trace labels are consed one by one. Their groups are united only on
return from the outermost level. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Transfer Pencil

variable {m a n h : ℕ} {K J O T : Type} [Field K] [Fintype O] [Fintype J] [Fintype T]
  {p : Zones (Fin m)} {i j : Fin m} {l : List (Fin m)}
  {C Z Z' : Matrix (Line m) (Line m) K} {R : Matrix (Line m) J K}
  {L : Matrix O (Line m) K} {A : Matrix Unit (Line m) K}
  {e : Epoch m J K} {k : O} {g : Gauge K}

def traceSet (p : Zones (Fin m)) (l : List (Fin m)) := p.cover l.toFinset

theorem trace_cons (p : Zones (Fin m)) (i : Fin m) (l : List (Fin m)) :
    traceSet p (i::l) = traceSet p l ∪ p.group i := by
  ext j
  simp [traceSet,Zones.cover,mem_biUnion,or_comm]

theorem trace_size (hp : p.Valid a) (l : List (Fin m)) :
    (traceSet p l).card ≤ l.length*a :=
  (Zones.cover_le hp _).trans (Nat.mul_le_mul_right _ (List.toFinset_card_le l))

inductive Answer (m : ℕ) where
  | pass
  | found (l : List (Fin m))
  | seeking (i : Fin m) (l : List (Fin m))

structure Focus (p : Zones (Fin m)) (L : Matrix O (Line m) K)
    (C : Matrix (Line m) (Line m) K) (R : Matrix (Line m) J K)
    (Z : Matrix (Line m) (Line m) K) (i : Fin m) (l : List (Fin m))
    (A : Matrix Unit (Line m) K) : Prop where
  active : i ∈ p.active
  selected : traceSet p (i::l) ⊆ p.active
  defends : Defends p L C (traceSet p (i::l)) (p.group i) (A*(axis K (p.group i))ᵀ)
  invokes : Large.invokes (p.group i) C R Z (A*(axis K (p.group i))ᵀ)

def Backed (p : Zones (Fin m)) (L : Matrix O (Line m) K)
    (C : Matrix (Line m) (Line m) K) (R : Matrix (Line m) J K)
    (Z : Matrix (Line m) (Line m) K) (A : Matrix Unit (Line m) K) : Answer m → Prop
  | .pass => False
  | .found l => traceSet p l ⊆ p.active ∧ ¬ Passive L C R (traceSet p l)
  | .seeking i l => Z ≠ 0 ∧ ∀ Z', (∀ j, Credit p C R Z' L (ann Z) j) →
      Focus p L C R Z' i l A

def Priced (g : Gauge K) (n h : ℕ) (A : Matrix Unit (Line m) K) : Answer m → Prop
  | .pass => True
  | .found l => l.length ≤ n
  | .seeking _ l => l.length ≤ n ∧ Row.Short g h A

omit [Fintype J] [Fintype O] in
theorem Fails.focus (h : Fails p i k e C Z L) (hp : p.Valid a) :
    Focus p L C e.rhs Z i [] (Review.oneRow L k) := by
  have he : Review.oneRow L k * (axis K (p.group i))ᵀ =
      Review.oneRow (L*(axis K (p.group i))ᵀ) k := by rw [mul_axis,mul_axis]; rfl
  have ht : traceSet p [i] = p.group i := by simp [traceSet,Zones.cover]
  refine ⟨h.1,ht.symm ▸ hp.saturated h.1,?_,?_⟩
  · rw [ht,he]; exact (Defends.full p L C (p.group i)).row k
  · rw [he]; exact h.2

variable {X : Matrix (Line (p.group i).card) T K} {r : T → Option (Fin m)}
  {y : Fin (p.group i).card → K} {t : T}

omit [Fintype O] in
theorem Focus.local (h : Focus p L C R Z i l A)
    (hs : Sourced p (p.group i) C R Z X r) :
    ¬ Reach.Silent (A*(axis K (p.group i))ᵀ) (localM (p.group i) C) X := by
  intro he
  apply h.invokes
  rw [← passive_all] at he ⊢
  exact he.restrict hs.spans.ge

def picked (A : Matrix Unit (Line m) K) (G : Finset (Fin m))
    (C : Matrix (Line m) (Line m) K) (y : Fin G.card → K) :=
  A*(axis K G)ᵀ * res (localM G C) (scales y)

theorem Focus.found (h : Focus p L C R Z i l A)
    (hs : Sourced p (p.group i) C R Z X r)
    (hr : regular (localM (p.group i) C) (scales y))
    (hn : (picked A (p.group i) C y * X) () t ≠ 0) (ht : r t = none) :
    Backed p L C R Z A (.found (i::l)) :=
  ⟨h.selected,h.defends.terminal h.selected hr hn (hs.head t ht)⟩

theorem Focus.seeking (h : Focus p L C R Z i l A) (hp : p.Valid a)
    (hs : Sourced p (p.group i) C R Z X r)
    (hr : regular (localM (p.group i) C) (scales y))
    (hn : (picked A (p.group i) C y * X) () t ≠ 0) (ht : r t = some j)
    (ha : Reach.Structure) (hl : Separate p L) :
    Backed p L C R Z
      (picked A (p.group i) C y * bridge C (p.group i) (p.group j) * axis K (p.group j))
      (.seeking j (i::l)) := by
  rcases hs.edge t j ht with he|⟨hj,hd,he⟩
  · apply False.elim
    apply hn
    change (picked A (p.group i) C y*X).col t () = 0
    rw [Matrix.col_mul_eq_mulVec_col,he,Matrix.mulVec_zero]
    rfl
  · constructor
    · intro hz
      rw [hz,Matrix.mul_zero,Matrix.mulVecLin_zero,LinearMap.range_zero,
        Submodule.mem_bot] at he
      apply hn
      change (picked A (p.group i) C y*X).col t () = 0
      rw [Matrix.col_mul_eq_mulVec_col,he,Matrix.mulVec_zero]
      rfl
    · intro Z' hZ'
      refine ⟨hj,?_,?_,?_⟩
      · rw [trace_cons]; exact union_subset h.selected (hp.saturated hj)
      · rw [trace_cons,Matrix.mul_assoc _ (axis K _),axis_short,Matrix.mul_one]
        exact h.defends.step hp ha hl hd hr
      · rw [Matrix.mul_assoc _ (axis K _),axis_short,Matrix.mul_one]
        exact next_failure (hZ' j) hj hn he

end Rank2.Large
