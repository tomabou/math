import NR53.GateNextRead
import NR53.ReserveAdmit

/-! Only an actual old active axis can receive a new mark. The null endpoint and the axis numbered zero use different codes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset PriorityTree
variable {H n j a k r b i : ℕ} {S : Finset ℕ}
  {A B K : Finset (Fin n)} {t : Book} {ρ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {M : Board} {q : Reserve.Index}

section

abbrev Printer (F : Type) := (ℕ × Book) × Reserve.Config F

def wanted (x : Printer F) (i : ℕ) :=
  decide (0 < i) && (!decide (x.2.2.2.1 < i)) && Reserve.oldAt x.2.1 (i-1)

def paint (x : Printer F) (M : Board) (i : ℕ) :=
  if wanted x i then mark x.1.1 x.1.2 M (i-1) else M

def Maps (x : Printer F) (A : Finset (Fin n)) :=
  ∀ j, wanted x j = true ↔ ∃ i ∈ A, i.val+1 = j

def tint (A K : Finset (Fin n)) (j : ℕ) :=
  A.filter fun i => i ∈ K ∨ i.val+1 = j

variable {x : Printer F}
theorem Shows.paint_one (d : Shows x.1.1 S x.1.2 σ A ρ) (v : Maps x A)
    (h : K ⊆ A) (p : blocksAt x.1.1 x.1.2 K M) (j : ℕ) :
    blocksAt x.1.1 x.1.2 (tint A K j) (paint x M j) := by
  unfold paint
  split
  next a =>
    obtain ⟨i,l,rfl⟩ := (v j).mp a
    have g : tint A K (i.val+1) = insert i K := by
      ext z
      simp only [tint,mem_filter,mem_insert,Nat.add_right_cancel_iff,Fin.val_inj]
      have u := @h z
      grind
    rw [g]
    exact d.marked p h l
  next a =>
    have g : tint A K j = K := by
      ext z
      simp only [tint,mem_filter]
      exact ⟨fun y => y.2.resolve_right (fun b => a ((v j).mpr ⟨_,y.1,b⟩)),
        fun y => ⟨h y,.inl y⟩⟩
    exact g.symm ▸ p

end

/-! A pair insertion makes exactly the two endpoints nonempty, even for a repeated contact. -/
def touched (A B : Finset (Fin n)) (q : Reserve.Index) :=
  A.filter fun i => i ∈ B ∨ 0 < Reserve.degree q (i.val+1)

theorem touched_sub : touched A B q ⊆ A := filter_subset ..

theorem inserted_degree (g : Reserve.Good q) (i j k : ℕ) :
    0 < Reserve.degree (Reserve.one q i j) k ↔ 0 < Reserve.degree q k ∨ k = i := by
  by_cases e : k = i
  · subst k
    have l := (Reserve.one_hit g i j i j).mpr (.inr ⟨rfl,rfl⟩)
    obtain ⟨r,t,_⟩ := l
    exact iff_of_true (Nat.zero_lt_of_lt t) (.inr rfl)
  simp [Reserve.degree,Reserve.one,store_other _ _ e,e]

theorem touched_one (g : Reserve.Good q) (i j : ℕ) :
    touched A B (Reserve.one q i j) = tint A (touched A B q) i := by
  ext k
  simp only [tint,touched,mem_filter,inserted_degree g]
  tauto

theorem touched_empty (A B : Finset (Fin n)) : touched A B Reserve.base = A ∩ B := by
  ext k
  simp [touched,Reserve.degree,Reserve.base,Reserve.blank]

/-! Maintain the physical mark board across both directed updates to the deduplicated reservation index. -/
section

def duo (x : Printer F) (M : Board) (u : ℕ × ℕ) :=
  paint x (paint x M u.1) u.2

variable {x : Printer F}
theorem Shows.paint_two (d : Shows x.1.1 S x.1.2 σ A ρ) (v : Maps x A)
    (g : Reserve.Good q) (p : blocksAt x.1.1 x.1.2 (touched A B q) M) (u : ℕ × ℕ) :
    blocksAt x.1.1 x.1.2 (touched A B (Reserve.add q u.1 u.2)) (duo x M u) := by
  have e := d.paint_one v touched_sub p u.1
  rw [← touched_one g u.1 u.2] at e
  rw [Reserve.add,touched_one ((Reserve.one_more ..).good g)]
  exact d.paint_one v touched_sub e u.2

end

/-! Read both endpoints of each new reservation, including ties with zero numerical entry. The order of insertions is the one used by the reservation code. -/
section
variable {x : Printer F} {d : Alarm.Record} {o : Ids} {u : ℕ → ℕ × ℕ}

section

def batch (x : Printer F) (M : Board) (u : ℕ → ℕ × ℕ) :=
  scan M (fun i z => duo x z (u i))

def beginAt (x : Printer F) (M : Board) (d : Alarm.Record) :=
  batch x M (fun i => (Reserve.first x.2.2.1 (Alarm.row (d.2 i)),Alarm.col (d.2 i)+1)) d.1

def extendAt (x : Printer F) (M : Board) (j : ℕ) :=
  batch x M (fun i => (j+1,i)) (Reserve.count x.2.2.1 x.2.2.2.1 j)

variable (e : Shows x.1.1 S x.1.2 σ A ρ) (v : Maps x A)
include e v
theorem Shows.paint_batch (g : Reserve.Good q)
    (p : blocksAt x.1.1 x.1.2 (touched A B q) M) (u : ℕ → ℕ × ℕ) (k : ℕ) :
    blocksAt x.1.1 x.1.2 (touched A B (Reserve.spread q u k)) (batch x M u k) := by
  induction k with
  | zero => exact p
  | succ k ih => exact e.paint_two v ((Reserve.spread_more q u k).good g) ih (u k)

theorem Shows.paint_seed (p : blocksAt x.1.1 x.1.2 (A ∩ B) M) (d : Alarm.Record) :
    blocksAt x.1.1 x.1.2 (touched A B (Reserve.seed x.2.2.1 d)) (beginAt x M d) := by
  rw [← touched_empty] at p
  exact e.paint_batch v Reserve.good_base p _ _

theorem Shows.paint_fan (g : Reserve.Good q)
    (p : blocksAt x.1.1 x.1.2 (touched A B q) M) (j : ℕ) :
    blocksAt x.1.1 x.1.2 (touched A B (Reserve.fan x.2.2.1 x.2.2.2.1 j q))
      (extendAt x M j) := e.paint_batch v g p _ _

end

/-! A sparse list of disappearing roots can be unordered and can repeat entries. Only active old axes receive marks. -/
def openings (x : Printer F) (o : Ids) :=
  batch x clear (fun i => (o.2 i + 1,0)) o.1

def Listed (o : Ids) (B : Finset (Fin n)) :=
  ∀ i : Fin n, i ∈ B ↔ ∃ j < o.1, o.2 j = i.val

theorem Shows.paint_roots (e : Shows x.1.1 S x.1.2 σ A ρ) (v : Maps x A)
    (l : Listed o B) :
    blocksAt x.1.1 x.1.2 (A ∩ B) (openings x o) := by
  classical
  let V := fun k => A.filter fun i => ∃ j < k, o.2 j = i.val
  have y : A ∩ B = V o.1 := by ext i; simp only [V,mem_inter,mem_filter,l i]
  have z (k : ℕ) : blocksAt x.1.1 x.1.2 (V k) (batch x clear (fun i => (o.2 i + 1,0)) k) := by
    induction k with
    | zero =>
      rw [show V 0 = ∅ by simp [V]]
      exact blocks_start ..
    | succ k ih =>
      have a := e.paint_one v (show V k ⊆ A from filter_subset ..) ih (o.2 k + 1)
      have p := e.paint_one v (filter_subset ..) a 0
      have t : tint A (tint A (V k) (o.2 k+1)) 0 = V (k+1) := by
        ext i
        simp only [tint,V,mem_filter,Nat.exists_lt_succ_right,Nat.add_right_cancel_iff,
          Nat.succ_ne_zero,or_false]
        grind
      rw [← t]
      exact p
  rw [y];exact z _

end

end NR53.OrderTree.Log
