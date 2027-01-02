import NR15.Tier.FoldOrder
/-! Scatter slots into the directory levels and certify the sorted inverse. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

def arrange (L D : Mem ℕ) (q : ℕ) (y : Mem Ids) : Mem Ids :=
  store y (L q) ((y (L q)).1+1,store (y (L q)).2 (D q) q)

def bucket (L D : Mem ℕ) := NR53.scan (fun _ => (0,fun _ => 0)) (arrange L D)
def sorted (v : Level.Index) (L : Mem ℕ) := bucket L (codes v L) v.1

theorem bucket_count (L D : Mem ℕ) (m k : ℕ) :
    (bucket L D m k).1 = (NR53.enumerate (fun j => decide (k = L j)) m).1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let ok := fun j => decide (k = L j)
    change (arrange L D m (bucket L D m) k).1 =
      (if ok m then pushId m (NR53.enumerate ok m) else NR53.enumerate ok m).1
    by_cases h : k = L m
    · subst k
      simp only [ok,arrange,store_same,decide_eq_true_eq,
        ite_true,pushId]
      exact congrArg Nat.succ ih
    simp only [ok,arrange,store_other _ _ h,decide_eq_true_eq,
      ite_eq_right h]
    exact ih

theorem sorted_count (p : Level.Sound n x) (k : ℕ) :
    (sorted (Level.directory x) (levels (book x)) k).1 = #(group p k) := by
  rw [sorted,bucket_count]
  apply Names.card
  apply names_iff _ (enumerate_spec _ _)
  intro q
  simp [levels_eq p,group,eq_comm]

theorem bucket_where (L D : Mem ℕ) (m q : ℕ)
    (u : q < m) (b : ∀ j < m, L q = L j → D q = D j → q = j) :
    (bucket L D m (L q)).2 (D q) = q := by
  induction m with
  | zero => omega
  | succ m ih =>
    change (arrange L D m (bucket L D m) (L q)).2 (D q) = q
    by_cases h : q = m
    · subst q
      simp [arrange]
    have l := ih (by omega) (fun j d => b j (by omega))
    by_cases e : L q = L m
    · have f : D q ≠ D m := fun a => h (b _ (lt_add_one m) e a)
      rw [arrange,e,store_same]
      simp only [store_other _ _ f,← e]
      exact l
    rw [arrange,store_other _ _ e]
    exact l

theorem sorted_get (p : Level.Sound n x) (q : Slot x) :
    (sorted (Level.directory x) (levels (book x)) (lev p q)).2 #(before p q) = q.val := by
  rw [sorted,← codes_eq p,← levels_eq p q]
  apply bucket_where _ _ _ _ q.isLt
  intro j l
  let r : Slot x := ⟨j,l⟩
  change levels (book x) q.val = levels (book x) r.val →
    codes (Level.directory x) (levels (book x)) q.val =
      codes (Level.directory x) (levels (book x)) r.val → q.val = r.val
  rw [levels_eq p,levels_eq p,codes_eq p,codes_eq p]
  exact fun a b => congrArg Fin.val (rank_unique a b)


theorem ranked (p : Level.Sound n x) (k : ℕ) :
    Ranked p k (sorted (Level.directory x) (levels (book x)) k) := by
  let y := sorted (Level.directory x) (levels (book x)) k
  have c : y.1 = #(group p k) := sorted_count p k
  have u (q : Bucket p k) : #(before p q.val) < y.1 :=
    (before_lt p q.val).trans_eq (by rw [q.property,c])
  let f : Bucket p k → Fin y.1 := fun q => ⟨_,u q⟩
  have b : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩
    · exact fun q r h => Subtype.ext (rank_unique (q.property.trans r.property.symm)
        (congrArg Fin.val h))
    rw [Fintype.card_fin,c]
    exact Fintype.card_subtype _
  let e := Equiv.ofBijective f b
  have d (j : Fin y.1) : #(before p (e.symm j).val) = j.val :=
    congrArg Fin.val (e.apply_symm_apply j)
  refine ⟨e.symm,fun j => ?_,fun i j h => ?_⟩
  · have l := sorted_get p (e.symm j).val
    rw [d j,(e.symm j).property] at l
    exact l
  by_contra! w
  have v := first_lt (Or.inl w) ((e.symm i).property.trans (e.symm j).property.symm)
  rw [d j,d i] at v
  exact h.not_ge v.le

def index (w : Book F) : Index :=
  (w.2,sorted w.2 (levels w),next w,spine w)

theorem valid (p : Level.Sound n x) : Valid p (index (book x)) :=
  by
    refine ⟨rfl,fun k _ => ranked p k,?_,?_,?_,?_⟩
    · intro q i m r
      exact next_slot m r
    · intro q i m
      exact next_empty (p:=p) (q:=q) (i:=i) m
    · exact heavy_iff p
    exact end_iff p

end NR15.Tier.Fold
