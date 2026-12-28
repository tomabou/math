import GMP.Time.Search.OrbitIssue

/-!
# A strict credit for each successful merge in either copy
-/

namespace GMP.Search.Orbit

open Mini

open Mini.Local Finset

def least (R : Rel) (i : ℕ) := ∀ j, R i j → i ≤ j

open Classical in
noncomputable def leaders (k : ℕ) (R : Rel) := (range k).filter (least R)

noncomputable def classes (k : ℕ) (R : Rel) := (leaders k R).card

variable {k x y : ℕ} {R S : Rel}

theorem classes_initial (k : ℕ) : classes k Eq = k := by
  have eq : leaders k Eq = range k := by
    ext i
    simp [leaders,least]
  rw [classes,eq,card_range]

theorem leaders_mem : x ∈ leaders k R ↔ x < k ∧ least R x := by
  simp [leaders]

theorem least_exists (e : Equivalence R) (h : x < k) : ∃ i ∈ leaders k R, R x i := by
  classical
  have found : ∃ i, R x i := ⟨x,e.refl _⟩
  have first := Nat.find_spec found
  have cap := Nat.find_min' found (e.refl x)
  exact ⟨_,leaders_mem.mpr ⟨cap.trans_lt h,
    fun _ q => Nat.find_min' found (e.trans first q)⟩,first⟩

theorem leaders_mono (h : Included R S) : leaders k S ⊆ leaders k R := by
  intro i v
  obtain ⟨a,g⟩ := leaders_mem.mp v
  exact leaders_mem.mpr ⟨a,fun _ e => g _ (h _ _ e)⟩

theorem classes_mono (k : ℕ) (h : Included R S) : classes k S ≤ classes k R :=
  card_le_card (leaders_mono h)

theorem classes_drop (e : Equivalence R) (g : Equivalence S)
    (w : Included R S) (a : x < k) (d : y < k) (sep : ¬R x y) (hit : S x y) :
    classes k S < classes k R := by
  apply card_lt_card
  refine ⟨leaders_mono w,?_⟩
  intro sub
  obtain ⟨i,v,m⟩ := least_exists e a
  obtain ⟨j,r,n⟩ := least_exists e d
  have u := g.trans (g.symm (w _ _ m)) (g.trans hit (w _ _ n))
  have h := (leaders_mem.mp (sub v)).2 _ u
  have q := (leaders_mem.mp (sub r)).2 _ (g.symm u)
  have eq := le_antisymm h q
  subst j
  exact sep (e.trans m (e.symm n))

theorem classes_join (e : Equivalence R) (a : x < k) (d : y < k) (sep : ¬R x y) :
    classes k (joinR R x y) < classes k R :=
  classes_drop e (joinR.equiv e x y) (fun _ _ h => .inl h) a d sep (.inr (.inl ⟨e.refl _,e.refl _⟩))

end GMP.Search.Orbit

