import NR53.PageSource

/-! Basic-operation cost of the interval comparisons and their ordered enumeration. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}
open Phys.Bands
namespace Pages
variable {lit : Mem Bool} {d₀ : ℕ}
open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}
variable {U : List (Fin x.width)} {δ : ℝ}

abbrev Operand (F : Type) := Mem Bool × Job F

/-! Assembly of the plan from the raw packet costs one linear scan per record, with no hidden access or equality oracle. -/

theorem ValidInput.sound (w : ValidInput lit x U) :
    ((access F).job (assemble (prepare lit x))).shape.Sound := by
  obtain ⟨b,α,π,q,P₀,A₀,H,W,h,_⟩ := w.licensed
  exact (w.source.runs h (w.source.prepared h)).masks h

theorem ValidInput.charge_le (w : ValidInput lit x U) (h : 0 < δ) :
    account δ (build lit x) ≤ charge δ x.width (4*(rowSet x.width lit).card+2) U.length := by
  obtain ⟨b,α,π,q,P₀,A₀,H,W,u,_⟩ := w.licensed
  have a := w.source.account (δ:=δ) u
  change account δ (build lit x) = charge δ x.width (stops lit x).1 U.length at a
  rw [a]
  exact charge_mono h le_rfl (stops_bound w.compact) le_rfl

/-! Locate the interval containing each raw index by a single forward scan. No unit-cost predecessor search is used. -/
def advance (d : Table) (o a : ℕ) :=
  if decide (cut d (a+1) = o+1) then a+1 else a

def posAt (d : Table) := scan 0 (advance d)

def assign (d : Table) :=
  scan (fun _ => 0) (fun o u => store u (o+1) (advance d o (u o)))

theorem has_index (d : Table) (v : i ≤ k) : assign d k i = posAt d i := by
  induction k generalizing i with
  | zero =>
    have t : i = 0 := by omega
    subst i;rfl
  | succ k ih =>
    change store (assign d k) (k+1) (advance d k (assign d k k)) i = _
    by_cases c : i = k+1
    · rw [c,store_same,ih le_rfl];rfl
    rw [store_other _ _ c]
    exact ih (by omega)

theorem locate (g : Exact w d) (q : i < cut d d.1) :
    posAt d i < d.1 ∧ cut d (posAt d i) ≤ i ∧ i < cut d (posAt d i+1) := by
  induction i with
  | zero =>
    have y : 0 < d.1 := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h,g.zero] at q
      omega
    have h := (g.walk _ y).add
    change 0 < d.1 ∧ cut d 0 ≤ 0 ∧ 0 < cut d (0+1)
    rw [g.zero]
    omega
  | succ i ih =>
    obtain ⟨b,u,v⟩ := ih (by omega)
    change advance d i (posAt d i) < _ ∧ cut d (advance d i (posAt d i)) ≤ _ ∧
      _ < cut d (advance d i (posAt d i)+1)
    unfold advance
    simp only [decide_eq_true_eq]
    split
    next e =>
      have h : posAt d i + 1 < d.1 := by
        by_contra t
        have r : posAt d i + 1 = d.1 := by omega
        rw [r] at e;omega
      have f := (g.walk _ h).add
      exact ⟨h,e.le,by omega⟩
    exact ⟨b,by omega,by omega⟩

theorem owner (g : Exact w d) (h : start w (pages w) = n) (v : i < n) :
    let a := assign d n i
    a < d.1 ∧ ∃ j ≤ len d a, i = cut d a + j := by
  rw [has_index d v.le]
  obtain ⟨b,t,z⟩ := locate g (v.trans_eq (g.last.trans h).symm)
  have e := (g.walk _ b).add
  exact ⟨b,i - cut d (posAt d i),by omega,by omega⟩

/-! Single-entry reads of the expanded result. Each access uses the original support and the price differences that serve as the run clock. -/
section
open Replace
variable {z' : Record F} {i₀ : Fin x.width}

abbrev Draft (F : Type) := Job F × Table × Delayed.Log F × Mem ℕ

def draft (x : Job F) (b : Record F) : Draft F :=
  (x,b.1,b.2.2.1,assign b.1 x.count)

def spanAt (y : Draft F) (o : ℕ) :=
  (y.1.flags o).2.2.1 - (y.1.flags (cut y.2.1 (y.2.2.2 o))).2.2.1

def twice (v : ℤ) := v + v

def readCell (y : Draft F) (o i : ℕ) : F :=
  Delayed.query y.2.2.1 (y.2.2.2 o) i (twice (spanAt y o))
    (twice (spanAt y o + (y.1.flags o).2.2.2.1))

def decoded (y : Draft F) (o : ℕ) : Replace.Directive :=
  let f := y.1.flags o
  ((y.2.2.1.1 (y.2.2.2 o)).1,fun _ => 0,f.2.2.1 - y.1.spent o,f.2.2.2.1,f.2.2.2.2)

def packet (y : Draft F) : Replace.Packet F :=
  (y.1.count,(y.1.width,tab (0,(fun _ => 0),0,0,fun _ => false) y.1.count (decoded y)),
    rectangle y.1.count y.1.width (readCell y))

theorem fee_diff (v : Source f x e s z) (u : Prepared x e r α π p s P₀ A₀ A Z W)
    (l : Slice z.1.1 d k) (a : j ≤ len d k) :
    (x.flags (cut d k+j)).2.2.1 - (x.flags (cut d k)).2.2.1 =
      (x.session e).elapsed (cut d k) j := by
  have h := l.upper
  rw [l.add] at h
  have c := l.lower
  have m := v.elapsed u l (t:=j) (by omega)
  unfold key at m
  rw [v.fee _ l.page _ (by omega) (by omega),v.fee _ l.page _ c (by omega)] at m
  exact m

theorem fee_next (u : Prepared x e r α π p s P₀ A₀ A Z W) (v : o+j < x.count) :
    (x.session e).elapsed o (j+1) =
      (x.session e).elapsed o j + (x.flags (o+j)).2.2.2.1 := by
  obtain ⟨_,_,a⟩ := u.point v
  rw [Session.elapsed,sum_range_succ,← a.length];rfl

end

end Pages

end NR53.Postorder.Split
