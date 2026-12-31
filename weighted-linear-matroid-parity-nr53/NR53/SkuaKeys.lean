import NR53.RazorbillIndex
import NR53.ReserveSweep
import NR53.Preimages

/-! A stack cell exposed after h−j−1 prior pops can only belong to a group with the pin stored in the following cell or in the initial header. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive.Wide
open Finset Phys.Uncut Branched.Refill.Fast Branched.Refill.Fast.Frozen
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k r n m z u ℓ t : ℕ} {b : Bank F} {s : Seed F} {P : Mem (Pile F)}
open Reserve
variable {B B₀ : Mem (Mem Ids)} {old : Cabinet F}

abbrev Basket := Mem (Mem Ids)

def noKeys : Basket := fun _ _ => (0,fun _ => 0)

def attach (B : Basket) (p t i : ℕ) : Basket :=
  store B p (store (B p) t (pushId i (B p t)))

theorem attach_at : attach B k j i k j = pushId i (B k j) := by
  rw [attach,store_same,store_same]

theorem attach_other (g : r ≠ k ∨ t ≠ j) : attach B k j i r t = B r t := by
  by_cases p : r = k
  · subst r
    rw [attach,store_same,store_other _ _ (g.resolve_left (not_not.mpr rfl))]
  rw [attach,store_other _ _ p]

theorem attach_keep (h : occurs (B r t) z) : occurs (attach B k j i r t) z := by
  by_cases p : r = k ∧ t = j
  · obtain ⟨rfl,rfl⟩ := p
    exact (attach_at.symm ▸ occurs_push.mpr (.inl h) : occurs (attach B r t i r t) z)
  rw [attach_other (not_and_or.mp p)]
  exact h

def previous (x : Cabinet F) (i j : ℕ) :=
  let a := x.2 i
  if j+1 = a.2.1 then x.1.1.1.1.2.1 i else (a.2.2 (j+1)).2.1

def offset (x : Cabinet F) (i j : ℕ) := (x.2 i).2.1 - (j+1)

def indexOne (x : Cabinet F) (i j : ℕ) (B : Basket) :=
  attach B (previous x i j) (offset x i j) i

def indexCell (b : Bank F) (x : Cabinet F) (i k : ℕ) (B : Basket) : Basket :=
  let a := lower b i k
  indexOne x i (mixed b i k) (indexOne x i (a-1) (indexOne x i a B))

def columns (b : Bank F) := b.1.2+1
def indexStep (b : Bank F) (x : Cabinet F) (t : ℕ) :=
  indexCell b x (t / columns b) (t % columns b)

def batches (b : Bank F) (x : Cabinet F) := scan noKeys (indexStep b x)
def prepareKeys (b : Bank F) (x : Cabinet F) := batches b x (b.1.1 * columns b)

/-! Key presence is monotone. Populate all three offsets even when some coincide or lie outside a live interval. -/
theorem index_has (x : Cabinet F) (i j : ℕ) (B : Basket) :
    occurs (indexOne x i j B (previous x i j) (offset x i j)) i := by
  rw [indexOne,attach_at,occurs_push]
  exact .inr rfl

theorem indexCell_has (h : j = lower b i k ∨ j+1 = lower b i k ∨ j = mixed b i k) :
    occurs (indexCell b old i k B (previous old i j) (offset old i j)) i := by
  rcases h with e|e|e
  · subst j
    exact attach_keep (attach_keep (index_has ..))
  · have g : j = lower b i k - 1 := by omega
    rw [g]
    exact attach_keep (index_has ..)
  subst j
  exact index_has ..

theorem batches_has (a : k < columns b) (t : ℕ) (h : i*columns b+k < t)
    (p : j = lower b i k ∨ j+1 = lower b i k ∨ j = mixed b i k) :
    occurs (batches b old t (previous old i j) (offset old i j)) i := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [batches,scan]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · subst t
      rw [indexStep,Nat.add_comm (i*columns b),Nat.add_mul_div_right _ _
        (Nat.zero_lt_of_lt a),Nat.div_eq_of_lt a,zero_add,Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt a]
      exact indexCell_has p
    exact attach_keep (attach_keep (attach_keep (ih e)))

theorem keys_has (hi : i < b.1.1) (p : Special b i j) :
    occurs (prepareKeys b old (previous old i j) (offset old i j)) i := by
  obtain ⟨k,h,d⟩ := p
  apply batches_has (Nat.lt_succ_of_le h) _ _ d
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ hi)
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left (Nat.lt_succ_of_le h) _

/-! For any choice of row heights, the total sizes of all requested buckets are bounded by three times the area of the old compressed directory. -/
def inventory (n : ℕ) (h : Mem ℕ) (B : Basket) :=
  ∑ a ∈ range n, ∑ j ∈ range (h a), (B a j).1

theorem sum_plus_one (f g : ℕ → ℕ) (v u : ℕ)
    (a : f u ≤ g u + 1) (b : ∀ i, i ≠ u → f i = g i) :
    (∑ i ∈ range v, f i) ≤ (∑ i ∈ range v, g i) + 1 := by
  calc
    _ ≤ ∑ i ∈ range v, (g i + if i = u then 1 else 0) := by
      apply sum_le_sum
      intro i _
      by_cases e : i = u
      · subst i
        simpa only [ite_true,eq_self] using a
      simp [e,b i e]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_eq']
      split <;> omega

theorem attach_mass (n : ℕ) (h : Mem ℕ) (B : Basket) (p t i : ℕ) :
    inventory n h (attach B p t i) ≤ inventory n h B + 1 := by
  unfold inventory
  apply sum_plus_one _ _ _ p
  · apply sum_plus_one _ _ _ t
    · rw [attach_at]
      exact le_rfl
    intro j e
    rw [attach_other (.inr e)]
  intro j e
  simp only [attach_other (Or.inl e)]

theorem batch_mass (n : ℕ) (h : Mem ℕ) (b : Bank F) (old : Cabinet F) (t : ℕ) :
    inventory n h (batches b old t) ≤ 3*t := by
  induction t with
  | zero => simp [batches,scan,noKeys,inventory]
  | succ t ih =>
    change inventory n h (indexStep b old t (batches b old t)) ≤ _
    unfold indexStep indexCell indexOne
    dsimp only
    apply le_trans (attach_mass ..)
    rw [Nat.mul_succ]
    exact Nat.succ_le_succ ((attach_mass ..).trans
      (Nat.succ_le_succ ((attach_mass ..).trans (Nat.succ_le_succ ih))))

theorem ready_mass (g : Primitive s n P) (old : Cabinet F) (h : Mem ℕ) :
    inventory n h (prepareKeys s.1.1 old) ≤ 3*capacity s :=
  (batch_mass ..).trans (Nat.mul_le_mul_left _ g.area)

/-! Initialize the index by one scan with three constant-length insertions per cell, including all reads of predecessor pins. -/
section
variable {b₀ : X → Bank F} {c₀ : X → Cabinet F}
  {B₁ : X → Basket} {i₀ j₀ t₀ : X → ℕ}

theorem fixed_attach (z : Fixed F B₁) (p : Fixed F i₀) (t : Fixed F t₀) (i : Fixed F j₀) :
    Fixed F (fun x => attach (B₁ x) (i₀ x) (t₀ x) (j₀ x)) :=
  z.put p ((z.get p).put t (i.pushId ((z.get p).get t)))

theorem fixed_indexOne (c : Fixed F c₀) (i : Fixed F i₀) (j : Fixed F j₀) (z : Fixed F B₁) :
    Fixed F (fun x => indexOne (c₀ x) (i₀ x) (j₀ x) (B₁ x)) := by
  have a := c.snd.get i
  have k := j.inc (.num 1)
  have e := (k.eq a.snd.fst).by_test (c.fst.fst.fst.fst.snd.fst.get i)
    (a.snd.snd.get k).snd.fst
  exact fixed_attach z e (a.snd.fst.dec k) i

theorem fixed_indexStep (b : Fixed F b₀) (c : Fixed F c₀) (t : Fixed F t₀) (z : Fixed F B₁) :
    Fixed F (fun x => indexStep (b₀ x) (c₀ x) (t₀ x) (B₁ x)) := by
  have l := b.fst.snd.inc (.num 1)
  have i := t.quot l
  have a := Frozen.fixed_cell b (t.rem l) i
  have u := a.fst.snd.fst.fst
  have d := u.inc (a.snd.snd.snd.fst.dec a.snd.snd.fst)
  exact fixed_indexOne c i d
    (fixed_indexOne c i (u.dec (.num 1)) (fixed_indexOne c i u z))

theorem paid_keys (a : I → Bank F × Cabinet F) (h : Budget T)
    (e : ∀ j, (((a j).1.1.1 * columns (a j).1 : ℕ) : ℝ) ≤ T j) :
    Paid F a (fun j => prepareKeys (a j).1 (a j).2) T := by
  have z := Fixed.var (F:=F) (X:=Bank F × Cabinet F)
  have g := Fixed.var (F:=F) (X:=((Bank F × Cabinet F) × ℕ) × Basket)
  have s : Fixed F (fun _ : Bank F × Cabinet F => noKeys) :=
    ((Fixed.num 0).pair (Fixed.num 0).empty).empty.empty
  exact (z.fst.fst.fst.times (z.fst.fst.snd.inc (.num 1))).payScan s
    (fixed_indexStep g.fst.fst.fst g.fst.fst.snd g.fst.snd g.snd) a h e

end

end NR53.Front.Archive.Wide
