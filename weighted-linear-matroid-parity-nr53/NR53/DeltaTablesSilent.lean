import NR53.DeltaTablesShift

/-! A list of changed cells may contain duplicates. Intermediate labels need not form a partition. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex
open Finset NR53.Held.Online.Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}
variable {I : Type*} {T : I → ℝ} {x : I → X}
  {n₁ m₁ r₁ t₁ w₁ : X → ℕ} {p₁ u₁ : X → Mem ℕ}
  {b₁ o₁ : X → Bool} {c₁ : X → Charts} {a₁ : X → Mem Bool}
open SparseKeys (Series Packet members Bounded)
variable {s₁ : X → Summary} {y₁ : X → Series} {Y : Series}

abbrev Ledger := Mem ℕ × Summary

def book (n m : ℕ) (p : Mem ℕ) : Ledger := (p,census n m p)

def adjust (m i k : ℕ) (L : Ledger) : Ledger :=
  (store L.1 i k,shiftAt m i (L.1 i) k L.2)

def patch (m : ℕ) (L : Ledger) (E : Mem ℕ) (u : Mem ℕ) :=
  scan L (fun j s => adjust m (E j) (u (E j)) s)

def covered (n : ℕ) (p u : Mem ℕ) (Y : Series) :=
  Bounded n Y ∧ ∀ i, p i ≠ u i → i ∈ members Y

theorem adjust_book (x : i < n) :
    adjust m i k (book n m p) = book n m (store p i k) := by
  exact Prod.ext rfl (shift_census x)

theorem patch_prefix (e : Bounded n Y) (l : k ≤ Y.1) :
    ∃ q, patch m (book n m p) Y.2 u k = book n m q ∧
      ∀ i, q i = if i ∈ (range k).image Y.2 then u i else p i := by
  induction k with
  | zero => exact ⟨p,rfl,fun i => by simp⟩
  | succ k ih =>
    obtain ⟨q,a,d⟩ := ih (by omega)
    refine ⟨store q (Y.2 k) (u (Y.2 k)),?_,?_⟩
    · change adjust m (Y.2 k) (u (Y.2 k)) (patch m (book n m p) Y.2 u k) = _
      rw [a,adjust_book (e _ l)]
    intro i
    rw [range_add_one,image_insert]
    by_cases b : i = Y.2 k
    · simp [b,store_same]
    simp only [store_other _ _ b,mem_insert,b,false_or,d]

theorem patch_exact (h : covered n p u Y) :
    patch m (book n m p) Y.2 u Y.1 = book n m u := by
  obtain ⟨q,a,d⟩ := patch_prefix (p:=p) (u:=u) (m:=m) h.1 le_rfl
  have z : q = u := by
    funext i
    rw [d]
    split
    · rfl
    next b => exact by_contra fun l => b (h.2 i l)
  rw [a,z]

theorem covered.rev (h : covered n p u Y) : covered n u p Y :=
  ⟨h.1,fun i d => h.2 i (Ne.symm d)⟩

/-! Only the labels at listed positions are evaluated. They may also be computed on demand from another physical state. -/
section
variable {L₁ : X → Ledger} {i₁ k₁ : X → ℕ}

theorem fixed_adjust (m : Fixed F m₁) (i : Fixed F i₁) (k : Fixed F k₁) (g : Fixed F L₁) :
    Fixed F (fun x => adjust (m₁ x) (i₁ x) (k₁ x) (L₁ x)) :=
  (g.fst.put i k).pair (fixed_shiftAt m i (g.fst.get i) k g.snd)

theorem paid_patch (m : Fixed F m₁) (L : Fixed F L₁) (E : Fixed F y₁)
    (r : Fixed F (fun z : X × ℕ => u₁ z.1 z.2)) (x : I → X) (v : Budget T)
    (c : ∀ i, ((y₁ (x i)).1:ℝ) ≤ T i) :
    Paid F x (fun i => patch (m₁ (x i)) (L₁ (x i)) (y₁ (x i)).2 (u₁ (x i)) (y₁ (x i)).1) T := by
  have a := Fixed.var (F:=F) (X:=(X × ℕ) × Ledger)
  have b := (a.fst.fst.seq E).snd.get a.fst.snd
  exact E.fst.payScan L (fixed_adjust (a.fst.fst.seq m) b
    ((a.fst.fst.pair b).seq r) a.snd) x v c

end

/-! The packet of possible bulk and local commands uses the two labels at each affected address. It does not require row traversal. -/
def enlist (p u : Mem ℕ) (Y : Series) (i : ℕ) :=
  if i < Y.1 then p (Y.2 i) else u (Y.2 (i-Y.1))

def suspects (n : ℕ) (p u : Mem ℕ) (Y : Series) : Packet :=
  (n,Y.1+Y.1,tab 0 (Y.1+Y.1) (enlist p u Y))

theorem suspects_bound (c : Classes n p) (v : Classes n u) (a : Bounded n Y) :
    Bounded n (suspects n p u Y).2 := by
  intro i z
  change i < Y.1+Y.1 at z
  change tab 0 _ _ i < n
  rw [tab_in _ _ z,enlist]
  split
  next h => exact c.bound _ (a _ h)
  exact v.bound _ (a _ (by omega))

theorem suspect_both (a : i ∈ members Y) :
    p i ∈ members (suspects n p u Y).2 ∧ u i ∈ members (suspects n p u Y).2 := by
  obtain ⟨j,y,rfl⟩ := mem_image.mp a
  have k := mem_range.mp y
  have g : j < Y.1+Y.1 := by omega
  have h : Y.1+j < Y.1+Y.1 := by omega
  constructor
  · refine mem_image.mpr ⟨j,mem_range.mpr g,?_⟩
    change tab 0 _ _ j = _
    rw [tab_in _ _ g,enlist,ite_eq_left k]
  refine mem_image.mpr ⟨Y.1+j,mem_range.mpr h,?_⟩
  change tab 0 _ _ (Y.1+j) = _
  rw [tab_in _ _ h,enlist,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem unaffected (a : covered n p u Y) (d : r ∉ members (suspects n p u Y).2) :
    ∀ i, p i = r ↔ u i = r := by
  intro i
  by_cases z : p i = u i
  · rw [z]
  have x := suspect_both (n:=n) (p:=p) (u:=u) (a.2 _ z)
  exact ⟨fun b => False.elim (d (b ▸ x.1)),fun b => False.elim (d (b ▸ x.2))⟩

theorem paid_suspects (n : Fixed F n₁) (p : Fixed F p₁) (u : Fixed F u₁)
    (a : Fixed F y₁) (x : I → X) (v : Budget T)
    (c : ∀ i, (↑((y₁ (x i)).1+(y₁ (x i)).1):ℝ) ≤ T i) :
    Paid F x (fun i => suspects (n₁ (x i)) (p₁ (x i)) (u₁ (x i)) (y₁ (x i))) T := by
  have b := Fixed.var (F:=F) (X:=X × ℕ)
  have g := b.fst.seq a
  have e := Fixed.by_test (b.snd.lt g.fst)
    ((b.fst.seq p).get (g.snd.get b.snd))
    ((b.fst.seq u).get (g.snd.get (b.snd.dec g.fst)))
  have l := a.fst.inc a.fst
  exact (n.paid x v).pair ((l.paid x v).pair (l.payTab (.num 0) e x v c))

/-! Outside the candidate list both classes at the key are identical. Neither a bulk nor a local transfer can occur in either direction. -/
theorem unchanged_large (h : ∀ j, p j = r ↔ u j = r) (y : p r = r) :
    Large n p r ↔ Large n u r := by
  simp only [Large,group,y,(h r).mp y,h]

theorem no_bulk (h : ∀ j, p j = r ↔ u j = r) : ¬Bulk n m p u o r := by
  intro e
  cases o
  · have z := (h r).mpr e.1
    exact e.2.2 ⟨z,(unchanged_large h z).mpr e.2.1,fun j _ => (h j).mpr⟩
  exact e.2.2 ((h r).mp e.1)

theorem no_detach (h : ∀ j, p j = r ↔ u j = r) : ¬Detach n m p u o r :=
  fun e => e.2.1 ((unchanged_large h e.1).mpr e.2.2.1)

theorem suspect_series (cr : Crossing n m p u) (e : covered n p u Y) (h : r < n)
    (z : tag (series F t b o n m p u r) < 4) :
    r ∈ members (suspects n p u Y).2 := by
  by_contra d
  have a := unaffected e d
  have w := mt (check_send (o:=o) cr.refines cr.size).mp (no_bulk a)
  have g := mt (check_free (o:=o) cr.refines cr.size cr.coarse h).mp (no_detach a)
  rw [series,action,ite_eq_right w,ite_eq_right g] at z
  exact lt_irrefl 4 z

theorem stamp_action {x : Charts} :
    time (action F t b o w x r) = t := by
  unfold action wholePart free
  split_ifs <;> rfl

theorem stamp_series : time (series F t b o n m p u r) = t := stamp_action

end NR53.Held.Online.Flex
