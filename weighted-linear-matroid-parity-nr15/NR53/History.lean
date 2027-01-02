import NR53.Strike

/-! Live singletons are indexed by the original unit IDs. A cached
basis has an ordered log of column eliminations, applied on demand. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Greedy
section
open Finset Matrix Module
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
variable {E : Coefs F r} {i : Fin p} {l k : Fin r}
variable [DecidableEq F] {x : Input F} {u v : Answer}

abbrev Pin (F : Type) := ℕ × Mem F
abbrev Log (F : Type) := Mem (Pin F)
abbrev Cache (F : Type) := Grid F × ℕ × Log F

def subtotal (c : Cache F) := c.2.1

def act (r : ℕ) (y : Pin F) (w : Mem F) :=
  tab 0 r (fun j => w j - y.2 j / y.2 y.1 * w y.1)

def column (r : ℕ) (c : Cache F) (t : ℕ) :=
  scan (tab 0 r (fun i => c.1 i t)) (fun i f => act r (c.2.2 i) f) (subtotal c)

def push (c : Cache F) (y : Pin F) : Cache F :=
  (c.1,subtotal c+1,store c.2.2 (subtotal c) y)

omit [Field F] [DecidableEq F] in
theorem push_count (c : Cache F) (y : Pin F) : subtotal (push c y) = subtotal c + 1 := rfl

omit [DecidableEq F] in
theorem later (r : ℕ) (c : Cache F) (t : ℕ) (y : Pin F) :
    column r (push c y) t = act r y (column r c t) := by
  let u := tab 0 r (fun i => c.1 i t)
  have q (m : ℕ) (h : m ≤ subtotal c) :
      scan u (fun i f => act r (store c.2.2 (subtotal c) y i) f) m =
      scan u (fun i f => act r (c.2.2 i) f) m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [scan,scan,store_other _ _ (by omega),ih (by omega)]
  unfold column
  rw [push_count,scan]
  dsimp only [push]
  rw [store_same,q _ le_rfl]

def Cached (c : Cache F) (A : Mat F r p) (S : Selection r) (E : Coefs F r) : Prop :=
  ∀ i : Fin p, ∀ b, ∀ l ∈ S,
    column r c (2*i.val+leg b) l.val = E l (A.col (i,b))

def loadRows (r p : ℕ) (a : Roster) (Y : Grid F) : Grid F :=
  let f := Refine.last (basisId p a) r
  tab (fun _ => 0) r (fun l => Y (f (2*p+l)))

def reset (r p : ℕ) (a : Roster) (Y : Grid F) : Cache F :=
  (loadRows r p a Y,0,fun _ => (0,fun _ => 0))

def start (x : Input F) (u : Answer) := reset x.rows x.pairs (roster (x,u)) (coords x (roster (x,u)))

omit [Field F] [DecidableEq F] in
theorem load_id {a : Roster} (o : Order J S a) (l : ↥S) :
    Refine.last (basisId p a) r (2*p+l.val.val) = (o.basisOrder (.inr l)).val := by
  have d : Chart.Points (basisId p a) (fun i => (⟨axisId (old o.basisOrder i),
      show axisId (old o.basisOrder i) < 2*p+r by
        rcases old o.basisOrder i with ⟨j,c⟩|j
        · cases c <;> simp [axisId,leg] <;> omega
        · simp [axisId]⟩ : Fin (2*p+r))) := o.basisId_eq
  have w := Swap.inverse_id d (fun _ _ e =>
    old_inj _ (axisId_inj (congrArg Fin.val e))) (o.basisOrder (.inr l))
  simp only [old,Function.comp_apply,Equiv.symm_apply_apply] at w
  exact w

theorem start_ok (h : Valid (x,u)) :
    ∃ E, Live x.matrix (pairsAt x u) (unitsAt x u) E ∧ Cached (start x u) x.matrix (unitsAt x u) E := by
  obtain ⟨o⟩ := h.order
  have w := initial h o.basisOrder
  refine ⟨_,w,?_⟩
  intro i b s y
  rw [w.entry o.basisOrder _ y,← coords_spec x o h]
  change tab 0 x.rows (fun j => loadRows _ _ _ _ j _) s.val = _
  rw [tab_in _ _ s.isLt,loadRows]
  dsimp only
  rw [tab_in _ _ s.isLt]
  exact congrArg (fun z => coords x (roster (x,u)) z (2*i.val+leg b))
    (load_id o (⟨s,y⟩ : ↥(unitsAt x u)))

end

/-! Reading one transformed column costs a single column scan
per pending pivot. Initial indexing costs linear time. -/
section
open Elim
variable {F : Type} [Field F] [DecidableEq F] {s : ℝ}
  {I : Type*} {X : Type} {T : I → ℝ}

theorem paid_reset (r p : I → ℕ) (a : I → Roster) (Y : I → Grid F)
    (h : Budget T) (le : ∀ i, (r i:ℝ) ≤ T i) :
    Paid F (fun i => (r i,p i,a i,Y i)) (fun i => reset (r i) (p i) (a i) (Y i)) T := by
  let A := ℕ × ℕ × Roster × Grid F
  let x : I → A := fun i => (r i,p i,a i,Y i)
  have z := Fixed.var (F := F) (X := A)
  have y := Fixed.var (F := F) (X := A × ℕ)
  have d := Swap.fixed_axis y.fst.snd.fst y.fst.snd.snd.fst y.snd
  have b := Refine.paid_last z.fst d x h le
  have w := Fixed.var (F := F) (X := A × Mem ℕ)
  have v := Fixed.var (F := F) (X := (A × Mem ℕ) × ℕ)
  have key := v.fst.snd.get (((Fixed.num 2).times v.fst.fst.snd.fst).inc v.snd)
  have row := v.fst.fst.snd.snd.snd.get key
  have L := ((Paid.input (a := x)).pair b).seq
    (w.fst.fst.payTab (Fixed.lit 0).empty row _ h le)
  exact L.pair (((Fixed.num 0).pair
    (((Fixed.num 0).pair (Fixed.lit 0).empty).empty)).paid x h)

theorem fixed_push {c : X → Cache F} {y : X → Pin F}
    (e : Fixed F c) (w : Fixed F y) : Fixed F fun i => push (c i) (y i) :=
  e.fst.pair ((e.snd.fst.inc (.num 1)).pair (e.snd.snd.put e.snd.fst w))

theorem paid_column (r : I → ℕ) (c : I → Cache F) (t : I → ℕ)
    (hr : ∀ i, 0 < r i) (le : ∀ i, (r i:ℝ) ≤ T i)
    (total : ∀ i, (subtotal (c i):ℝ) * r i ≤ T i) :
    Paid F (fun i => (r i,c i,t i)) (fun i => column (r i) (c i) (t i)) T := by
  let A := ℕ × Cache F × ℕ
  let x : I → A := fun i => (r i,c i,t i)
  let n := fun i => subtotal (c i)
  let s := fun i => scan (tab 0 (r i) (fun j => (c i).1 j (t i)))
    (fun j w => act (r i) ((c i).2.2 j) w)
  have u := Budget.of_nat hr
  have h := u.grow le
  have z := Fixed.var (F := F) (X := A)
  have b := Fixed.var (F := F) (X := A × ℕ)
  have init := z.fst.payTab (.lit 0) ((b.fst.snd.fst.fst.get b.snd).get b.fst.snd.snd)
    x h le
  apply Paid.loop (n := n) (s := s) h u 1 (fun i => by simpa using total i)
    (z.snd.fst.snd.fst.paid x h) init
  have d := Fixed.var (F := F) (X := (A × ℕ) × Mem F)
  have w := Fixed.var (F := F) (X := ((A × ℕ) × Mem F) × ℕ)
  have pin := w.fst.fst.fst.snd.fst.snd.snd.get w.fst.fst.snd
  have f := w.fst.snd
  have k := ((pin.snd.get w.snd).div (pin.snd.get pin.fst)).mul (f.get pin.fst)
  exact d.fst.fst.fst.payTab (.lit 0) ((f.get w.snd).sub k) _
    (fun j => u j.1) (fun j => le_rfl)

end

end NR53.Ordinary.Greedy
