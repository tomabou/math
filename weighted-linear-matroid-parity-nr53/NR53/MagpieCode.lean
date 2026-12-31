import NR53.VergeKeys
import NR53.RackShift
import NR53.RackInit

/-! Update the list handles at both endpoints of every relabeling. The old list view is kept as a physical companion to the editable groups. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Finset Front Reserve.Bundle
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k n m r s t b : ℕ} {x : I → X} {d e : Ids} {q : Mem Bool}
  {f g : ℕ → Bool} {a : (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {B : I → Index} {D : I → Ids} {S : I → Shelf}
  {v : Mem ℕ} {A : I → (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {P Q : I → ℕ → Bool} {K : I → ℕ}
open Classical
variable {y : Bins} {j₀ : ℕ} {b₀ b₁ : Filing} {Z : I → Bins} {F₀ F₁ : I → Filing}

def revised (z : Bins) (a b : Filing) (d : Ids) :=
  let f := fun i => (b.2.1 i).1
  overWrite (overWrite z f (keyList a.1 d)) f (keyList b.1 d)

def endpoint (a b : Filing) (d : Ids) (k : ℕ) :=
  (∃ i, occurs d i ∧ a.1 i = k) ∨ (∃ i, occurs d i ∧ b.1 i = k)

theorem revised_at (z : Bins) (a b : Filing) (d : Ids) (k : ℕ) :
    revised z a b d k = if endpoint a b d k then (b.2.1 k).1 else z k := by
  simp only [revised,overWrite_read,keyList_seen,endpoint]
  by_cases q : ∃ i, occurs d i ∧ a.1 i = k <;>
    by_cases s : ∃ i, occurs d i ∧ b.1 i = k <;> simp [q,s]

theorem paid_revised (a : Paid F x F₀ T) (b : Paid F x F₁ T)
    (e : Paid F x Z T) (r : Paid F x D T) (h : Budget T)
    (l : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F x (fun i => revised (Z i) (F₀ i) (F₁ i) (D i)) T := by
  apply (b.pair (a.pair (e.pair r))).seq
  let q := fun i => (F₁ i,F₀ i,Z i,D i)
  have v : Budget (fun _ : I => (1:ℝ)) := fun _ => le_rfl
  have p := Paid.input (F:=F) (a:=q) (T:=T)
  have u : Paid F (fun j : I × ℕ => (q j.1,j.2)) (fun j => ((F₁ j.1).2.1 j.2).1)
      (fun _ => 1) :=
    (Fixed.left.fst.snd.fst.get Fixed.right).fst.paid _ (fun _ => le_rfl)
  have r₀ := paid_keyList p.snd.fst.fst p.snd.snd.snd h l
  have r₁ := paid_keyList p.fst.fst p.snd.snd.snd h l
  have c := paid_overWrite (u:=fun i j => ((F₁ i).2.1 j).1) p.snd.snd.fst r₀ h v
    (fun i => by rw [mul_one];exact l i) u
  exact paid_overWrite (u:=fun i j => ((F₁ i).2.1 j).1) c r₁ h v (fun i => by rw [mul_one];exact l i) u

/-! Initialize all handles once by a paid table pass. Unused labels have the empty list. -/
def pageStart (n : ℕ) (a : Filing) := tab Reserve.nil n (fun i => (a.2.1 i).1)

theorem pageStart_at (e : i < n) :
    pageStart n b₀ i = (b₀.2.1 i).1 :=
  tab_in Reserve.nil (fun k => (b₀.2.1 k).1) e

theorem paid_pageStart (a : Paid F x F₀ T) (m : Paid F x K T) (h : Budget T)
    (v : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => pageStart (K i) (F₀ i)) T := by
  apply (m.pair a).seq
  have f := Fixed.var (F:=F) (X:=(ℕ × Filing) × ℕ)
  exact Fixed.left.payTab fixed_nil (f.fst.snd.snd.fst.get f.snd).fst _ h v

/-! The companion lists are duplicate-free and report precisely the current members. The order itself is permitted to change. -/
def Companions (n : ℕ) (v : Mem ℕ) (y : Bins) :=
  ∀ k < n, Simple (y k) ∧ ∀ i, occurs (y k) i ↔ i < n ∧ v i = k

theorem Grouped.start_pages (q : Grouped n b₀) :
    Companions n b₀.1 (pageStart n b₀) := by
  intro k e
  rw [pageStart_at e]
  exact ⟨(q.ready k).exact.1,q.members k⟩

theorem Companions.revise (p : Companions n b₀.1 y) (q : Grouped n b₁)
    (e : ∀ i < n, ¬occurs d i → b₀.1 i = b₁.1 i) :
    Companions n b₁.1 (revised y b₀ b₁ d) := by
  intro k u
  rw [revised_at]
  split
  · exact ⟨(q.ready k).exact.1,q.members k⟩
  next h =>
    refine ⟨(p k u).1,fun i => ?_⟩
    rw [(p k u).2]
    apply and_congr_right
    intro l
    by_cases g : occurs d i
    · exact ⟨fun r => (h (.inl ⟨i,g,r⟩)).elim,fun r => (h (.inr ⟨i,g,r⟩)).elim⟩
    rw [e i l g]

/-! The length of the canonical increasing list is the number of axes carrying that key. -/
theorem bin_length (a : Mem ℕ) (n k : ℕ) :
    (bins a n k).1 = ∑ i ∈ range n, if a i = k then 1 else 0 := by
  induction n with
  | zero => simp [bins,scan,Reserve.nil]
  | succ n ih =>
    change (store (bins a n) (a n) (pushId n (bins a n (a n))) k).1 = _
    rw [sum_range_succ,← ih]
    by_cases e : k = a n
    · subst k
      rw [store_same,ite_eq_left rfl];rfl
    rw [store_other _ _ e,ite_eq_right (Ne.symm e),Nat.add_zero]

theorem bin_filter (a : Mem ℕ) (n k : ℕ) :
    (bins a n k).1 = (univ.filter fun i : Fin n => a i.val = k).card := by
  rw [bin_length,card_filter,Fin.sum_univ_eq_sum_range (fun i => if a i = k then 1 else 0)]

/-! Every reported length agrees with canonical grouping, including at keys with no members. -/
theorem Companions.lengths (p : Companions n v y) (h : k < n) :
    (y k).1 = (bins v n k).1 := by
  have e : (range (y k).1).image (y k).2 =
      (univ.filter fun i : Fin n => v i.val = k).image Fin.val := by
    ext j
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨i,t,rfl⟩
      obtain ⟨a,b⟩ := ((p k h).2 _).mp ⟨i,mem_range.mp t,rfl⟩
      exact ⟨⟨_,a⟩,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩
    rintro ⟨i,g,rfl⟩
    obtain ⟨t,a,b⟩ := ((p k h).2 i.val).mpr ⟨i.isLt,(mem_filter.mp g).2⟩
    exact ⟨t,mem_range.mpr a,b⟩
  have u : Set.InjOn (y k).2 (range (y k).1) := fun _ i _ j =>
    (p k h).1 _ (mem_range.mp i) _ (mem_range.mp j)
  have z := congrArg Finset.card e
  rw [card_image_of_injOn u,card_range,card_image_of_injective _ Fin.val_injective] at z
  exact z.trans (bin_filter v n k).symm

/-! Programs giving the initial and incremental views from the same editable directories. -/
abbrev PageIn := Bins × Filing × Filing × Ids

def pageUpdate (z : PageIn) := revised z.1 z.2.1 z.2.2.1 z.2.2.2

theorem page_update_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F PageIn Bins) (C : ℕ), ∀ z,
      (p.run z).1 = pageUpdate z ∧ (p.run z).2 ≤ C*(z.2.2.2.1+1) := by
  let T := fun z : PageIn => ((z.2.2.2.1+1:ℕ):ℝ)
  have b : Budget T := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have q := Paid.input (a:=@id PageIn) (F:=F) (T:=T)
  obtain ⟨p,C,e⟩ := paid_revised q.snd.fst q.snd.snd.fst q.fst q.snd.snd.snd b
    (fun _ => Nat.cast_le.mpr (Nat.le_succ _))
  refine ⟨p,C,fun z => ⟨(e z).1,?_⟩⟩
  have u : ((p.run z).2:ℝ) ≤ (C:ℝ)*((z.2.2.2.1+1:ℕ):ℝ) := (e z).2
  exact_mod_cast u

end NR53.Reserve.Strand
