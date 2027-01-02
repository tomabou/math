import NR53.WideLabPackGate
import NR53.WideLabPackStripPay
import NR53.BalancePoint
import NR53.WideLabUpperTapeOld
import NR53.CableOldStep

/-! Each bisection step uses a scalar test and one mask probe. The grid charges their sum over coordinates and intervals. -/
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
open NR53.Branched NR53.Branched.Refill
variable {y : Refill.File F} {v : Fast.Ranges}
open Phys.Bands
variable {z : Postorder.Job F} {u : Ids}

namespace Board

abbrev Look := ((Board × Table) × ℕ) × ℕ
def seek (x : Board) : ℝ := logFactor x.count
def rowTime (x : Board) := ((x.span:ℝ)+1)*seek x
def gridTime (x : Board) (d : Table) := ((d.1:ℝ)+1)*rowTime x

theorem seek_pos (x : Board) : 1 ≤ seek x := by
  unfold seek;exact_mod_cast logFactor_pos _

theorem row_pos (x : Board) : 1 ≤ rowTime x :=
  one_le_mul_of_one_le_of_one_le (by simp) (seek_pos _)

theorem grid_pos (x : Board) (d : Table) : 1 ≤ gridTime x d :=
  one_le_mul_of_one_le_of_one_le (by simp) (row_pos _)

theorem paid_first (a : ι → Look) :
    Paid F a (fun j => first (a j).1.1.1 (a j).1.1.2 (a j).1.2 (a j).2)
      (fun j => seek (a j).1.1.1) := by
  have y := Fixed.var (F:=F) (X:=Look × ℕ)
  have f := y.fst.fst.fst.fst
  have d := y.fst.fst.fst.snd.snd
  have k := y.fst.fst.snd
  have g := (f.fst.fst.snd.get y.snd).snd.snd.snd.snd
  have r := (y.snd.lt (d.get k).snd).branch (.bit false)
    ((y.snd.lt (d.get (k.inc (.num 1))).snd).branch (g.get y.fst.snd) (.bit true))
  have u := Fixed.var (F:=F) (X:=Look)
  have t := Bisect.paid (a:=a) (f:=fun j => present (a j).1.1.1 (a j).1.1.2 (a j).1.2 (a j).2)
    (T:=fun _ => 1) (fun _ => le_rfl) u.fst.fst.fst.fst.fst.fst
    (r.paid (fun j : ι × ℕ => (a j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at t
  exact t

theorem paid_row (a : ι → (Board × Table) × ℕ) :
    Paid F a (fun j => row (a j).1.1 (a j).1.2 (a j).2) (fun j => rowTime (a j).1.1) := by
  have g : Budget (fun j => rowTime (a j).1.1) := fun _ => row_pos _
  have u := Fixed.var (F:=F) (X:=(Board × Table) × ℕ)
  exact Paid.tabulate (n:=fun j => (a j).1.1.span) (base:=fun _ => 0)
    (f:=fun j => first (a j).1.1 (a j).1.2 (a j).2) (U:=fun j => seek (a j).1.1) g
    (fun _ => seek_pos _) 1 (fun j => by
      rw [Nat.cast_one,one_mul,rowTime]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (zero_le_one.trans (seek_pos _)))
    (u.fst.fst.snd.paid a g) ((Fixed.num 0).paid a g) (paid_first _)

theorem paid_grid (a : ι → Board × Table) :
    Paid F a (fun j => grid (a j).1 (a j).2) (fun j => gridTime (a j).1 (a j).2) := by
  have g : Budget (fun j => gridTime (a j).1 (a j).2) := fun _ => grid_pos _ _
  have u := Fixed.var (F:=F) (X:=Board × Table)
  exact Paid.tabulate (n:=fun j => (a j).2.1) (base:=fun _ _ => 0)
    (f:=fun j => row (a j).1 (a j).2) (U:=fun j => rowTime (a j).1) g
    (fun _ => row_pos _) 1 (fun j => by
      rw [Nat.cast_one,one_mul,gridTime]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (zero_le_one.trans (row_pos _)))
    (u.snd.fst.paid a g) ((Fixed.num 0).empty.paid a g) (paid_row _)

end Board

/-! Cumulative durations, unscaled. The clock of a masked coordinate within a run uses just two scalar probes. -/
section
open Phys Phys.Reader.Collect.Balance
variable {a₀ : Board} {ω : Replace.Packet F} {M : Mem (Pile F)}

def delta (x : Strip) (o : ℕ) := (x.flags o).2.2.2.1
def forward (x : Strip) := scan (fun _ => (0:ℤ))
  (fun o z => store z (o+1) (z o + delta x o))
def clock (x : Strip) := forward x x.count
theorem saved_time (x : Strip) (u : i ≤ k) : forward x k i = forward x i i := by
  induction k,u using Nat.le_induction with
  | base => rfl
  | succ k u ih =>
    change store (forward x k) (k+1) _ i = _
    rw [store_other _ _ (by omega),ih]

theorem clock_next (u : i < x.count) :
    clock x (i+1) = clock x i + delta x i := by
  rw [clock,saved_time _ u,saved_time _ u.le,forward,scan,store_same]

theorem paid_clock (a : ι → Strip) (h : Budget T) (q : ∀ i, ((a i).count:ℝ) ≤ T i) :
    Paid F a (fun i => clock (a i)) T := by
  let p := Fixed.var (F:=F) (X:=(Strip × ℕ) × Mem ℤ)
  let g := (p.fst.fst.fst.snd.get p.fst.snd).snd.snd.snd.fst
  exact Fixed.left.fst.payScan (Fixed.int 0).empty
    (p.snd.put (p.fst.snd.inc (.num 1)) ((p.snd.get p.fst.snd).plus g)) a h q

def Clocks (a₀ : Board) (d : Table) := (d,clock a₀.1,a₀.grid d)
abbrev Times := Table × Mem ℤ × Grid ℕ

def runsFor (v₀ : Times) (i k : ℕ) :=
  v₀.2.1 (pt v₀.1 (k+1)) - v₀.2.1 (v₀.2.2 k i)

theorem paid_clocks (a : ι → Board × Table) (h : Budget T)
    (q : ∀ i, ((a i).1.count:ℝ) ≤ T i) (w : ∀ i, Board.gridTime (a i).1 (a i).2 ≤ T i) :
    Paid F a (fun i => Clocks (a i).1 (a i).2) T :=
  Paid.input.snd.pair ((Paid.input.fst.fst.seq (paid_clock _ h q)).pair
    ((Board.paid_grid _).mono w))

/-! For the old lower stacks, a reverse pass over intervals gives the suffix length at every needed boundary. -/
section

def backward (v₀ : Times) (i : ℕ) := scan (fun _ => (0:ℤ)) fun q z =>
  let k := v₀.1.1 - (q+1)
  store z k (z (k+1) + runsFor v₀ i k)
def ages (v₀ : Times) (n : ℕ) := tab (fun _ => 0) n (fun i => backward v₀ i v₀.1.1)

variable {v₀ : Times}

theorem shadow (i : ℕ) (q : ℕ) (h : q ≤ v₀.1.1) (y : v₀.1.1-q ≤ k) (b : k ≤ v₀.1.1) :
    backward v₀ i q k = backward v₀ i (v₀.1.1-k) k := by
  induction q with
  | zero => rw [show v₀.1.1-k = 0 by omega]
  | succ q ih =>
    rcases (show v₀.1.1-(q+1) ≤ k from y).eq_or_lt with e|e
    · rw [show v₀.1.1-k = q+1 by omega]
    change store (backward v₀ i q) (v₀.1.1-(q+1)) _ k = _
    rw [store_other _ _ (by omega)]
    exact ih (by omega) (by omega)

theorem ages_zero (b : i < n) : ages v₀ n i v₀.1.1 = 0 := by
  rw [ages,tab_in _ _ b,shadow _ _ le_rfl (by omega) le_rfl,Nat.sub_self]
  rfl

theorem ages_step (b : i < n) (h : k < v₀.1.1) :
    ages v₀ n i k = ages v₀ n i (k+1) + runsFor v₀ i k := by
  rw [ages,tab_in _ _ b,shadow _ _ le_rfl (by omega) h.le]
  let q := v₀.1.1-(k+1)
  have e : v₀.1.1-k = q+1 := by unfold q; omega
  have s : v₀.1.1-(q+1) = k := by omega
  rw [e]
  change store (backward v₀ i q) (v₀.1.1-(q+1)) _ k = _
  simp only [s,store_same]
  rw [shadow _ _ le_rfl (by omega) h]
  rfl

def Pegged (x : Strip) (ω : Replace.Packet F) := x.1 = (ω.1,ω.2.1.2)

theorem Pieces.span_time (g : Pieces a₀.1 a₀.span r d) (p : Pegged a₀.1 ω)
    (h : k < d.1) (e : i < a₀.span) :
    suffix ω i (pt d k) =
      suffix ω i (pt d (k+1)) + runsFor (Clocks a₀ d) i k := by
  let c := a₀.grid d k i
  obtain ⟨l,u,w⟩ := g.gate h e
  have q : ∀ j, pt d k ≤ j → j ≤ pt d (k+1) →
      suffix ω i (pt d k) = suffix ω i j + (clock a₀.1 j - clock a₀.1 (min j c)) := by
    intro j a v
    induction j,a using Nat.le_induction with
    | base => rw [min_eq_left l,sub_self,add_zero]
    | succ j a ih =>
      have b : j < a₀.1.count := lt_of_lt_of_le v (g.blocks.upper h)
      have f : ω.2.1.2 = a₀.1.flags := (congrArg Prod.snd p).symm
      rw [ih (by omega),suffix_succ _ _ j,f]
      change ∀ o, _ → _ → ((a₀.1.flags o).2.2.2.2 i = true ↔ c ≤ o) at w
      by_cases y : c ≤ j
      · rw [ite_eq_left ((w j a v).mpr y),min_eq_right y,
          min_eq_right (Nat.le_succ_of_le y),clock_next b]
        unfold delta
        ring
      rw [ite_eq_right (mt (w j a v).mp y),min_eq_left (by omega),min_eq_left (by omega)]
      ring
  have y := q _ (g.blocks.step _ h).le le_rfl
  rw [min_eq_right u] at y
  exact y

end

/-! One backwards clock scan for each old coordinate. -/
theorem Pieces.age (g : Pieces a₀.1 a₀.span r d) (p : Pegged a₀.1 ω)
    (h : k ≤ d.1) (e : i < a₀.span) :
    ages (Clocks a₀ d) a₀.span i k = suffix ω i (pt d k) := by
  have v (j) (m : j ≤ d.1) :
      ∀ k, k+j = d.1 → ages (Clocks a₀ d) a₀.span i k = suffix ω i (pt d k) := by
    induction j with
    | zero =>
      intro k y
      rw [Nat.add_zero] at y
      subst k
      rw [g.blocks.last,show a₀.1.count = ω.1 from congrArg Prod.fst p,suffix_end]
      exact ages_zero e
    | succ j ih =>
      intro k y
      have w : k < d.1 := by omega
      rw [ages_step e (show k < (Clocks a₀ d).1.1 from w),
        ih (by omega) _ (by omega),g.span_time p w e]
  exact v (d.1-k) (by omega) k (by omega)

theorem paid_backward (a : ι → Times × ℕ) (h : Budget T)
    (b : ∀ i, ((a i).1.1.1:ℝ) ≤ T i) :
    Paid F a (fun i => backward (a i).1 (a i).2 (a i).1.1.1) T := by
  let z := Fixed.var (F:=F) (X:=((Times × ℕ) × ℕ) × Mem ℤ)
  let p := z.fst.fst.fst
  let k := p.fst.fst.dec (z.fst.snd.inc (.num 1))
  let n := k.inc (.num 1)
  let m := (p.fst.snd.get n).snd
  let t := (p.snd.snd.get k).get z.fst.fst.snd
  let w := (p.snd.fst.get m).minus (p.snd.fst.get t)
  exact Fixed.left.fst.fst.payScan (Fixed.int 0).empty
    (z.snd.put k ((z.snd.get n).plus w)) _ h b

def area (m n : ℕ) : ℝ := ((m:ℝ)+1)*((n:ℝ)+1)
theorem area_budget (m n : ℕ) : 1 ≤ area m n :=
  one_le_mul_of_one_le_of_one_le (by simp) (by simp)

theorem paid_ages (a : ι → Times × ℕ) :
    Paid F a (fun i => ages (a i).1 (a i).2)
      (fun i => area (a i).2 (a i).1.1.1) := by
  have h : Budget (fun i => area (a i).2 (a i).1.1.1) := fun _ => area_budget ..
  let u := fun i => ((a i).1.1.1:ℝ)+1
  have q : Budget u := fun _ => by unfold u;simp
  have p (i) : ((a i).2:ℝ)*u i ≤ ((1:ℕ):ℝ)*area (a i).2 (a i).1.1.1 := by
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans (q i))
  exact Paid.tabulate (n:=fun i => (a i).2)
    (f:=fun i j => backward (a i).1 j (a i).1.1.1) h q 1 p
    Paid.input.snd ((Fixed.int 0).empty.paid _ h)
    (Paid.input.fst.fst.pair Paid.input.snd |>.seq (paid_backward _ (fun i => q i.1)
      (fun i => le_add_of_nonneg_right zero_le_one)))

/-! The packet itself supplies support, pivot value and pivot address at every positive node. -/
section
variable {κ : Spin.Archive F (Fin n)}

def CheckRow (κ : Spin.Archive F (Fin n)) (k : ℕ) :=
  (∃ j, (κ.flags k).1 = (κ.axes j).val ∧ κ.col k j = 1) ∧
    ∀ i, ¬κ.zone k i → κ.col k i = 0

theorem checked_row {L : Set (Fin n)} {π p s : Fin n → ℤ} {t : ℤ} {j : Fin n}
    {v : Fin n → F} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    (h : κ.Known o L π p s t j v A) (u : v j = 1) (e : ∀ i ∉ L, v i = 0) :
    CheckRow κ o := by
  refine ⟨⟨j,h.pin,?_⟩,fun i b => ?_⟩
  · rw [h.row,u]
  rw [h.row]
  exact e i (mt (h.area i).mpr b)

variable {π p₀ s : Fin n → ℤ} {Q : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {R : Bool}
theorem checked {α : Spin.Structure (Fin n)} (h : Spin.Kept κ.Known R o α π p₀ s Q A)
    (a : o ≤ k) (b : k < o+α.nodes) : CheckRow κ k := by
  induction h with
  | void | pair => simp only [Structure.nodes] at b; omega
  | @merge idx β γ _ _ _ _ _ _ _ _ _ _ ih ik =>
    simp only [Structure.nodes,← Nat.add_assoc] at b
    by_cases t : k < idx + β.nodes
    · exact ih a t
    exact ik (le_of_not_gt t) b
  | @raise idx α _ _ _ _ _ _ _ _ h₀ _ _ _ _ _ _ _ _ small _ _ req ih =>
    rw [Structure.nodes,← Nat.add_assoc] at b
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with m|rfl
    · exact ih a m
    exact checked_row req h₀ small
  | adjust _ _ _ ih => exact ih a b

theorem checked_upper {α : Upper (Fin n)} {ρ : Fin n → Fin n}
    (h : Upper.Kept κ.Known R o α ρ π p₀ s Q A)
    (a : o ≤ k) (b : k < o+α.nodes) : CheckRow κ k := by
  induction h with
  | real e => exact checked e a b
  | cut => rw [Upper.nodes] at b;omega
  | @merge idx β γ _ _ _ _ _ _ _ _ _ _ _ ih ik =>
    rw [Upper.nodes,← Nat.add_assoc] at b
    by_cases t : k < idx + β.nodes
    · exact ih a t
    exact ik (le_of_not_gt t) b
  | @raise idx α _ _ _ _ _ _ _ _ _ h₀ _ _ _ _ _ _ _ _ small _ _ req ih =>
    rw [Upper.nodes,← Nat.add_assoc] at b
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with m|rfl
    · exact ih a m
    exact checked_row req h₀ small
  | adjust _ _ _ ih => exact ih a b

def Checked (n : ℕ) (ω : Replace.Packet F) := ∀ k < ω.1, CheckRow (orderTag n ω) k

theorem column_at (ω : Replace.Packet F) (b : k < ω.1) (i : Fin n) :
    (orderTag n ω).col k i = ω.2.2 k i.val :=
  rectangle_in ω.2.2 b i.isLt

theorem Checked.unit (c : Checked n ω) (b : k < ω.1) :
    ∃ j : Fin n, (ω.2.1.2 k).1 = j.val ∧ ω.2.2 k j.val = 1 := by
  obtain ⟨j,q,e⟩ := (c k b).1
  exact ⟨j,q,by rwa [← column_at ω b j]⟩

theorem Checked.small (c : Checked n ω) (b : k < ω.1) (i : Fin n)
    (h : ¬(ω.2.1.2 k).2.2.2.2 i.val = true) : ω.2.2 k i.val = 0 := by
  rw [← column_at ω b i]
  exact (c k b).2 i h

end

/-! Compression uses a single scalar per coordinate and interval besides the known pivot value one. -/
section
variable {b₀ : Grid F}

theorem Pegged.count (p : Pegged x ω) : x.count = ω.1 := congrArg Prod.fst p
theorem Pegged.flags (p : Pegged x ω) : x.flags = ω.2.1.2 := by exact (congrArg Prod.snd p : x.1.2 = (ω.1,ω.2.1.2).2)

theorem end_eq (g : Pieces x n r d) (h : k < d.1) :
    pt d k + len d k = tip d k := by
  have := g.blocks.step k h
  rw [len,tip]
  omega

theorem span_eq (g : Pieces x n r d) (h : k < d.1) :
    pt d k + (len d k+1) = pt d (k+1) := by
  rw [← Nat.add_assoc,end_eq g h,g.blocks.next h]

def Tallies (n : ℕ) (ω : Replace.Packet F) (d : Table) (b₀ : Grid F) :=
  ∀ k, k < d.1 → ∀ i, i < n → i ≠ (ω.2.1.2 (tip d k)).1 →
    b₀ k i = ∑ l ∈ range (len d k+1), ω.2.2 (pt d k+l) i

theorem Pieces.shared (g : Pieces x n r d) (p : Pegged x ω) (c : Checked n ω)
    (h : k < d.1) :
    ∃ j : Fin n, SameKey (orderTag n ω) (pt d k) (len d k) j := by
  obtain ⟨j,v,_⟩ := c.unit ((g.blocks.room h).trans_eq p.count)
  have room (l) (a : l ≤ len d k) : pt d k+l < ω.1 :=
    (Nat.add_le_add_left a _).trans_lt ((end_eq g h).trans_lt
      ((g.blocks.room h).trans_eq p.count))
  have pin (l) (a : l ≤ len d k) : (ω.2.1.2 (pt d k+l)).1 = j.val := by
    refine Eq.trans ?_ v
    rw [← p.flags]
    exact g.blocks.same k h _ (Nat.le_add_right _ _)
      (by rw [← span_eq g h];omega)
  refine ⟨j,room,pin,fun l a => ?_⟩
  obtain ⟨i,w,u⟩ := c.unit (room l a)
  obtain rfl : j = i := Fin.ext ((pin l a).symm.trans w)
  rwa [column_at _ (room l a)]

def packed (a₀ : Board) (d : Table) (b₀ : Grid F) : Replace.Packet F :=
  (d.1,(a₀.span,tab (0,(fun _ => 0),0,0,fun _ => false) d.1
    (fun k => a₀.1.flags (tip d k))),
    rectangle d.1 a₀.span
      (fun k i => if i = a₀.1.key (tip d k) then 1 else b₀ k i))

theorem Pieces.aggregate (g : Pieces a₀.1 a₀.span r d) (p : Pegged a₀.1 ω)
    (c : Checked a₀.span ω) (y₀ : Tallies a₀.span ω d b₀) (h : k < d.1) :
    ∃ j, PackedOld (orderTag a₀.span ω) (pt d k) (len d k) j
      (orderTag a₀.span (packed a₀ d b₀)) k := by
  obtain ⟨j,v⟩ := g.shared p c h
  have e := v.pin _ le_rfl
  change (ω.2.1.2 (pt d k+len d k)).1 = j.val at e
  rw [end_eq g h] at e
  have t : a₀.1.key (tip d k) = j.val := by rw [Strip.key,p.flags,e]
  refine ⟨j,v,h,fun _ => rfl,?_,fun i => ?_⟩
  · change ((Pack.packed a₀ d b₀).2.1.2 k).1 = j.val
    simp only [Pack.packed,tab_in _ _ h]
    exact t
  rw [column_at _ h]
  dsimp only [Pack.packed]
  rw [rectangle_in _ h i.isLt,t]
  by_cases z : i = j
  · subst i
    rw [ite_eq_left rfl]
    exact (Replace.Streak.intact (fun t b => v.unit _ (Nat.le_of_lt_succ b))).symm
  have a : i.val ≠ j.val := fun h => z (Fin.ext h)
  rw [ite_eq_right a,y₀ _ h _ i.isLt (by rwa [e]),Replace.Streak.merge]
  simp only [Wedge.offset,Skew.axis,Pi.single_eq_of_ne (Ne.symm z),zero_add,sub_zero]
  apply sum_congr rfl
  intro l hl
  exact (column_at ω (v.old l (Nat.le_of_lt_succ (mem_range.mp hl))) i).symm

end

end

end NR53.Wedge.Spin.Deferred.Ledger.Pack
