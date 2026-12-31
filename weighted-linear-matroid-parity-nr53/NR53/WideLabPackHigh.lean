import NR53.WideLabPackBound
import NR53.WideLabLandedRows
import NR53.StackRunCell

/-! Boundary masks are produced by direct-address writes. The bound does not assume a distinct-address list. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Pack
open Finset Matrix Skew Front Nested Postorder.Split Postorder.Split.Pages
open Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {i j k l n m o t r b a q : ℕ} {ι : Type*} {T : ι → ℝ}
  {p : Mem ℕ} {d : Table} {f f₀ f₁ : Mem Bool} {w : Ids}
open Branched.Reduce
variable {x : Strip}
local notation "pt" => Postorder.Split.cut

def pinSet (w : Ids) : Mem Bool :=
  scan (fun _ => false) (fun i v => store v (w.2 i) true) w.1

theorem pinSet_spec (w : Ids) (a : ℕ) : pinSet w a = true ↔ ∃ i < w.1, w.2 i = a := by
  unfold pinSet
  generalize w.1 = m
  induction m with
  | zero => simp [scan]
  | succ m h =>
    rw [scan,store]
    split
    next e => exact iff_of_true rfl ⟨m,Nat.lt_succ_self _,e.symm⟩
    next e =>
      rw [h]
      constructor
      · rintro ⟨i,t,y⟩
        exact ⟨i,Nat.lt_succ_of_lt t,y⟩
      rintro ⟨i,t,y⟩
      exact ⟨i,lt_of_le_of_ne (Nat.le_of_lt_succ t) (by rintro rfl; exact e y.symm),y⟩

theorem mark_bound (h : ∀ i < n, f i = true → ∃ j < w.1, w.2 j = i) :
    (marks n f).card ≤ w.1 := by
  have a : marks n f ⊆ (range w.1).image w.2 := by
    intro i t
    obtain ⟨t,b⟩ := mem_filter.mp t
    obtain ⟨j,q,m⟩ := h _ (mem_range.mp t) b
    exact mem_image.mpr ⟨j,mem_range.mpr q,m⟩
  exact (card_le_card a).trans (card_image_le.trans_eq (card_range _))

theorem pin_bound (w : Ids) (n : ℕ) : (marks n (pinSet w)).card ≤ w.1 :=
  mark_bound (fun _ _ h => (pinSet_spec ..).mp h)

theorem union_bound (n : ℕ) (f g : Mem Bool) :
    (marks n (fun i => f i || g i)).card ≤ (marks n f).card + (marks n g).card := by
  have y : marks n (fun i => f i || g i) = marks n f ∪ marks n g := by
    ext
    simp [marks,and_or_left]
  rw [y]
  exact card_union_le _ _

theorem paid_pinSet (a : ι → Ids) (h : Budget T) (b : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => pinSet (a i)) T := by
  let p := Fixed.var (F:=F) (X:=(Ids × ℕ) × Mem Bool)
  exact Fixed.left.payScan (Fixed.bit false).empty
    (p.snd.put (p.fst.fst.snd.get p.fst.snd) (.bit true)) a h b

def tips (d : Table) : Ids := (d.1,tab 0 d.1 (tip d))
theorem tips_hit (h : k < d.1) : pinSet (tips d) (tip d k) = true :=
  (pinSet_spec ..).mpr ⟨k,h,tab_in _ _ h⟩

theorem paid_tips (a : ι → Table) (h : Budget T) (b : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => tips (a i)) T := by
  let z := Fixed.var (F:=F) (X:=Table × ℕ)
  exact Paid.input.fst.pair (Fixed.left.payTab (.num 0)
    ((z.fst.snd.get (z.snd.inc (.num 1))).snd.dec (.num 1)) a h b)

/-! Splitting an upper run after the previous ordinary exchange reuses its physical range index. -/
section
open NR53.Branched NR53.Branched.Refill
variable {y : Refill.File F} {v : Fast.Ranges}

def upper (y : Refill.File F) (v : Fast.Ranges) (w : Ids) : Strip :=
  ((y.count,y.flags),pinSet (tips v.1),w)

theorem in_range (g : Blocks n p d) (h : i < n) (t : pinSet (tips d) i = false) :
    ∃ k < d.1, pt d k ≤ i ∧ i+1 < pt d (k+1) := by
  obtain ⟨k,z,a,b⟩ := g.inside h
  refine ⟨k,z,a,lt_of_le_of_ne b ?_⟩
  intro e
  have r : i = tip d k := by rw [tip,← e];rfl
  exact Bool.false_ne_true (t.symm.trans (r.symm ▸ tips_hit z))

theorem upper_ranges (g : Fast.Good y v) (b : y.rows ≤ y.width)
    (m : NR53.Branched.UpperFile.Wave.KeepsRows y.width y.rows y.tape v.1)
    (l : ∀ o, o < y.count → ∃ i < y.rows, (y.flags o).2.2.2.2 i = true)
    (s : ∃ L, (orderTag y.width y.tape).Span 0 y.count L)
    (u : ∀ i, i < w.1 → w.2 i < y.width) :
    Strata (upper y v w) y.width y.rows := by
  let x := upper y v w
  have a := g.partition
  refine ⟨?_,?_,?_,?_,fun k r _ => l _ (Nat.lt_of_succ_lt r),?_,b,u⟩
  · intro i e
    apply Bool.eq_true_of_not_eq_false
    intro t
    have h : i < y.count := by change i+1 = y.count at e;omega
    obtain ⟨k,z,_,f⟩ := in_range a h t
    exact (f.trans_le (a.upper z)).ne e
  · intro i e t
    obtain ⟨k,z,h,f⟩ := in_range a (Nat.lt_of_succ_lt e) t
    exact (a.same k z i h (Nat.lt_of_succ_lt f)).trans
      (a.same k z (i+1) (Nat.le_succ_of_le h) f).symm
  · intro i e t j b₀ y₀
    obtain ⟨k,z,h,f⟩ := in_range a (Nat.lt_of_succ_lt e) t
    exact (g.live k z _ (Nat.le_succ_of_le h) f _ b₀).mpr
      (Nat.le_succ_of_le ((g.live k z _ h (Nat.lt_of_succ_lt f) _ b₀).mp y₀))
  · intro i e t j b₀ y₀
    obtain ⟨k,z,h,f⟩ := in_range a (Nat.lt_of_succ_lt e) t
    have u₀ := m k z (i-pt v.1 k) (by rw [len];omega) ⟨j,b₀.trans_le b⟩ b₀
    rw [← Nat.add_assoc,Nat.add_sub_of_le h] at u₀
    exact u₀ y₀
  intro i j t r a b₀ p q c d₀
  obtain ⟨_,h⟩ := s
  exact (Or.resolve_right (h.nested i j (Nat.zero_le _) t r)
    (fun e => e ⟨a,b₀⟩ p q)) ⟨c,d₀⟩

/-! On the entrance side mark the last record of every saved root and its predecessor. Thus the changing duration of a cut is never absorbed into its former descendants. -/
section
open Phys.Bands
variable {z : Postorder.Job F} {u : Ids}

def lights (n r : ℕ) := tab false n (fun i => decide (i < r))
def fences (n : ℕ) (f : Mem Bool) (s : Ids) :=
  tab false n (fun k => f k || pinSet s k || pinSet s (k+1))
def lower (z : Postorder.Job F) (r : ℕ) (u w : Ids) : Strip :=
  ((z.count,z.flags),fences z.count (edgeBits (lights z.width r) z) u,w)

theorem fences_card (n : ℕ) (f : Mem Bool) (s : Ids) :
    (marks n (fences n f s)).card ≤ (marks n f).card + 2*s.1 := by
  have e : marks n (fences n f s) =
      marks n (fun i => (f i || pinSet s i) || pinSet s (i+1)) := by
    ext i
    simp only [marks,mem_filter,mem_range]
    exact and_congr_right (fun h => by rw [fences,tab_in _ _ h])
  rw [e]
  have t : (marks n (fun i => pinSet s (i+1))).card ≤ s.1 := by
    apply mark_bound (w:=(s.1,fun j => s.2 j - 1))
    intro i _ b
    obtain ⟨a,b,e⟩ := (pinSet_spec ..).mp b
    exact ⟨a,b,show s.2 a - 1 = i by rw [e];rfl⟩
  have h := pin_bound s n
  exact (union_bound n (fun i => f i || pinSet s i) (fun i => pinSet s (i+1))).trans
    ((Nat.add_le_add (union_bound n f (pinSet s)) t).trans (by omega))

theorem thin_edge (h : k+1 < z.count) (t : (lower z r u w).endBit k = false) :
    keyAt (lights z.width r) z k = keyAt (lights z.width r) z (k+1) := by
  by_contra d
  have e := (edge_test (Nat.lt_of_succ_lt h)).mpr (fun _ => d)
  change fences z.count _ _ k = false at t
  simp [fences,tab_in _ _ (Nat.lt_of_succ_lt h),e] at t

theorem lower_ranges (g : Phys.Bands.Compact z.width (lights z.width r) z.1) (b : r ≤ z.width)
    (a : ∀ i, i < w.1 → w.2 i < z.width) :
    Strata (lower z r u w) z.width r := by
  refine ⟨?_,fun _ h t => (g.same h (Nat.le_succ _) (thin_edge h t)).2,?_,?_,?_,?_,b,a⟩
  · intro i h
    change i+1 = z.count at h
    have b : i < z.count := by omega
    have y : edgeBits (lights z.width r) z i = true := (edge_test b).mpr (by omega)
    change fences z.count _ _ i = true
    simp [fences,b,y]
  · intro k h t i y p
    exact (g.same h (Nat.le_succ _) (thin_edge h t)).1 (show (⟨i,y⟩ : Fin z.width) ∈ _ from p)
  · intro k h t i y p
    let j : Fin z.width := ⟨i,y.trans_le b⟩
    exact agree_rows (congrArg Prod.fst (thin_edge h t)).symm j p
      (by simp [Phys.Bands.colors,lights,j,y,y.trans_le b])
  · intro k h _
    obtain ⟨i,u,f⟩ := (g.live (Nat.lt_of_succ_lt h)).2
    exact ⟨i.val,by simpa [lights,i.isLt] using f,u⟩
  intro k l t h i p u v a r m
  rcases t.eq_or_lt with rfl|t
  · exact m
  exact g.nested h t (i:=⟨i,p⟩) u v (show (⟨a,r⟩ : Fin z.width) ∈ _ from m)

end

end

end NR53.Wedge.Spin.Deferred.Ledger.Pack
