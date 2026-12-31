import NR53.InitLabPeriodCreateSlot
import NR53.InitLabPeriodStopsMove

/-! Flat leaves are binary. The other exposed leaves are exactly the roots that passed the row threshold. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Phys.Reader Wedge.Recover
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m H d t N : ℕ}
  {i j a k : Fin n} {L K : Set (Fin n)} {s p π r : Fin n → ℤ}
  {u g z z' : Fin n → Pile F} {B : Plate F n} {P : FamilyOut F (Fin n)}
  {γ : Fin n → Bool} {root : Fin n → Fin n} {c : Stock F} {t₁ : Palette n m}
  {A : Tagged F (Fin n) (Fin m)} {α : Fin n → Fin m → Prop}
  {μ ρ : Fin n → ℕ} {σ τ : Fin n → Set (Fin n) → Prop}
  {x y : Cabinet F}
variable [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ G}
  {S : Set G} {pieces : G → FamilyOut F (Fin n)}
variable {π' : Fin n → ℤ} {M : Set (Fin n)}
open Ordinary Recovery.Extract Substitute.Pool
variable {r₀ : ℕ} {q : Selection r₀} {ℓ : Layout m q n} {b : Addr}
  {u₀ : Mem ℕ} {y₀ : Tableau F} {D : ℕ}
open Packing Tables Phys.Bands.Level Matrix
variable {l : IndexStack F} {a₀ : Tables} {C : Matrix (Fin n) (Fin n) F}
  {f : Fin n → Prop} {I : Type*} {T₀ : I → ℝ}

theorem pile_past (x : Cabinet F) (i : Fin n) (t : ℕ) :
    (past x t i).2.2 = (piles n x i).2.2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [past_lower]
    exact ih

theorem real_at (q : Verified x C root s)
    (w : r₀ ≤ n) (f : i ∈ cell x t j) (b : cutDepth D (x.2 i.val) = t)
    (h : ¬Virtual r₀ H x D t j) :
    inVirtual (tables n r₀ D H x) i.val ≠ true := by
  intro m
  obtain ⟨k,e,v,a⟩ := (in_virtual q w).mp m
  obtain ⟨_,r,_⟩ := q.members v.1 a
  have he := r.symm.trans b
  rw [he] at v a
  have hj : j = k := Fin.ext (f.2.symm.trans a.2)
  exact h (hj.symm ▸ v)

theorem flat_two (q : Verified x C root s)
    (a : j ∈ cell x t j) (e : ¬ t < Bands.Level.depth x j.val) : TwoAxes (cell x t j) := by
  obtain ⟨_,_,w,h,_⟩ := q.branch a
  obtain ⟨i,v,b⟩ := w.other
  have y : (past x t j).2.1 = 0 := by rw [past_depth];omega
  cases h with
  | node _ _ _ p => exact ((p.exists_at _ a).ne' y).elim
  | leaf _ f =>
    refine ⟨i,j,fun k z => or_iff_not_imp_right.mpr ?_⟩
    exact fun h => q.pairs k j i ((f k).mp z) ((f i).mp v) h b

/-! The existing index stack provides the tag and local book for every real nonbinary cut. -/
theorem Verified.create_archive (q₁ : Verified x C root s)
    (r : r₀ = x.1.1.1.1.1.2) (size : r₀ ≤ n)
    (color : Front.paint n x.1.1 = s) (w : IndexStack.Kept α x f l)
    (dead : ∀ i : Fin n, f i → Bands.Level.depth x i.val = 0)
    (edge : Cut x D t j) (wide : ¬ TwoAxes (cell x t j))
    (real : ∀ i ∈ cell x t j, inVirtual (tables n r₀ D H x) i.val ≠ true)
    (d : ℕ) (b : Addr) :
    let v := tables n r₀ D H x
    let y := trimmed n v x
    ∃ A, Archived (Stock.create n m d x v b l) α (Stock.columns n x)
      s (leafPrice n y) (piles n y) j (cell x t j) (outside x t) (past x t) A := by
  have read := w.slots
  have lim := w.size
  rw [← r,color] at read
  rw [← r] at lim
  obtain ⟨A,a⟩ := q₁.read_badge (α:=α)
    (v:=IndexStack.memory l (small n r₀) s) edge.held edge.edge color
    IndexStack.flexible read dead
  obtain ⟨_,_,_,_,history⟩ := q₁.branch edge.held
  have untouched (i) (h : i ∈ cell x t j) :=
    kept_past x (real i h) 0
  intro v y
  have eq (i) (h : i ∈ cell x t j) :
      piles n y i = piles n x i := untouched i h
  refine ⟨A,archived_at a ?_ ?_ ?_ ?_ wide lim ?_ rfl
    (Stock.create_saved q₁ edge r size (real j edge.held))⟩
  · intro i h
    refine ⟨(history i h).1,?_⟩
    rw [leafPrice,startPrices,eq i h]
    exact (history i h).2
  · intro i h
    change (Stock.create n m d x v b l).levels n i = _
    rw [Stock.create_levels,newMark,ite_eq_right (real i h),firstMark,Period.mark,
      (q₁.members edge h).2.1,past_depth]
    rfl
  · intro i h
    rw [past_depth]
    exact Nat.sub_pos_of_lt (q₁.members edge h).1
  · intro i h k _
    rw [pile_past x i,eq i h]
  rw [r]
  exact rows_of_side _ _

/-! Each large entry branch has the one stored frame required by its projected virtual leaf. -/
theorem Verified.create_hidden (q₁ : Verified x C root s) (size : r₀ ≤ n)
    (u₀ : 0 < H) (edge : Virtual r₀ H x D t j)
    (d : ℕ) (b : Addr) (l : IndexStack F) (α : Fin n → Fin m → Prop)
    (h : ℕ) :
    let v := tables n r₀ D H x
    let y := trimmed n v x
    Stops (Stock.create n m d x v b l) α (Stock.columns n x)
      s (leafPrice n y) h (piles n y) j (cell x t j) := by
  intro v y
  have e (i) (z : i ∈ cell x t j) := (in_virtual q₁ size).mpr ⟨j,t,edge,z⟩
  obtain ⟨_,_,a,_⟩ := q₁.branch edge.1.held
  refine .hidden ((wide_card a.held a.other).mp (virtual_wide q₁ edge u₀)) ?_ ?_ ?_
  · intro i z
    rw [Stock.create_virtual]
    exact e i z
  · intro i z
    change (Stock.create n m d x v b l).levels n i = _
    rw [Stock.create_levels,newMark,ite_eq_left (e i z)]
  intro i z
  rw [← pile_past y i t]
  exact ((visible_card q₁ size edge z).cells 0 Nat.zero_lt_one).symm

/-! Every branch of the visible forest stops at its exact entry mark, and all retained charges are local. -/
theorem Verified.partitioned (q₁ : Verified x C root s)
    (r : r₀ = x.1.1.1.1.1.2) (size : r₀ ≤ n)
    (color : Front.paint n x.1.1 = s) (w : IndexStack.Kept α x f l)
    (dead : ∀ i : Fin n, f i → Bands.Level.depth x i.val = 0)
    (h : 0 < H) (D d : ℕ) (b : Addr) {B₀ : ℕ} (limit : 4*H ≤ B₀) :
    let v := tables n r₀ D H x
    let y := trimmed n v x
    Partitioned (Stock.create n m d x v b l) α (Stock.columns n x) s B₀ y := by
  dsimp only [Partitioned]
  rw [Stock.create_levels]
  apply (q₁.sheltered r₀ D H).map (q₁.trimmed_order size D H)
  rintro j L v ⟨t,rfl,e⟩
  by_cases high : Virtual r₀ H x D t j
  · exact q₁.create_hidden size h high d b l α B₀
  have a (i) (z : i ∈ cell x t j) := real_at q₁ size z (e i z) high
  have z' (i) (z : i ∈ cell x t j) :
      (Stock.create n m d x (tables n r₀ D H x) b l).virtual i.val ≠ true := by
    rw [Stock.create_virtual]
    exact a i z
  by_cases two : TwoAxes (cell x t j)
  · exact .pair two z'
  have edge : Cut x D t j :=
    ⟨v,lt_of_not_ge (fun w => two (flat_two q₁ v (not_lt.mpr w))),e j v⟩
  have light : branchRows r₀ x t j < 4*H := lt_of_not_ge fun p => high ⟨edge,p⟩
  obtain ⟨A,y⟩ := q₁.create_archive r size color w dead edge two a d b
  refine .kept two z' ?_ ⟨_,_,A,y⟩
  rw [rows_of_count _ r]
  exact Nat.succ_le_of_lt (light.trans_le limit)

theorem Verified.locked_labels (q₁ : Verified x C root s) (size : r₀ ≤ n)
    (D d H m : ℕ) (b : Addr) (l : IndexStack F) :
    let v := tables n r₀ D H x
    let y := trimmed n v x
    let c := Stock.create n m d x v b l
    Locked D 0 (c.levels n) (firstLabel n D x) y ∧
      c.LabelsAt (Stock.columns n y) m d ∧
      Bands.Ordered n y := by
  refine ⟨?_,Stock.create_labels _,q₁.trimmed_order size D H⟩
  rw [Stock.create_levels]
  exact q₁.locked_start size D H

end NR53.Branched.Rescan.Period
