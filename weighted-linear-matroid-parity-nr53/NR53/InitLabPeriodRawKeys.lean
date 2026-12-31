import NR53.InitLabPeriodRealNames
import NR53.BookRunInside
import NR53.RestitchPriority

/-! Use original pair names for the directory while preserving the visible mixed file. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}

namespace Bound

def rekey (x : Refill.File F) (name : Mem ℕ) : Refill.File F := (x.1,name)

def atFile (x : Refill.File F) (v : Fast.Ranges) (m : ℕ) (name tip : Mem ℕ) :
    Slim.Start F := (Fast.cache (rekey x name) v,m,tip)

theorem root_slots (u : Upper.Kept (tag x n).Known a 0 X ρ π p s P B)
    (w : Refill.Labels root ρ X)
    (labels : ∀ i, name i.val = (ν i).val) (fibres : ∀ i, root i = root (ν i))
    (size : x.width = n) (len : x.count = X.nodes) : Slim.Roots (rekey x name) := by
  have c := linked_upper u w
  have l (i : ℕ) (e : i < (rekey x name).width) : i < n := e.trans_eq size
  constructor
  · intro i e
    let k := (⟨i,l i e⟩ : Fin n)
    exact (labels k).trans_lt ((ν k).isLt.trans_eq size.symm)
  intro o h i e t
  let k := (⟨i,l i e⟩ : Fin n)
  have y : Selected x n o (ν k) := by
    change Fast.touches x o (ν k).val = true
    rw [← labels]
    exact t
  have f : o < 0 + X.nodes := (show o < x.count from h).trans_eq (by simp [len])
  exact c.2 o (Nat.zero_le _) f _ y k (fibres k)

theorem fits (u : Upper.Kept (tag x n).Known a 0 X ρ π p s P B)
    (w : Refill.Labels root ρ X)
    (labels : ∀ i, name i.val = (ν i).val) (fibres : ∀ i, root i = root (ν i))
    (size : x.width = n) (len : x.count = X.nodes) (g : Fast.Good x v)
    (l : Slim.Nested x) (r : x.rows ≤ x.width) (h : m ≤ x.width) (tip : Mem ℕ) :
    Slim.Fits (atFile x v m name tip) :=
  ⟨rfl,⟨g.partition,g.inside,g.live,g.hit⟩,⟨l.has,l.up⟩,
    root_slots u w labels fibres size len,r,h⟩

end Bound

/-! Changing only the initial root labels leaves every price and priority comparison unchanged. -/
section
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}

namespace Bound

theorem cell_eq (e : name i.val = x.root i.val) (o : ℕ) :
    (rekey x name).cell i.val o = x.cell i.val o := by
  induction o with
  | zero =>
    change (name i.val,x.table.2 i.val,blankPile F) = (x.root i.val,x.table.2 i.val,blankPile F)
    rw [e]
  | succ o ih =>
    exact congrArg (x.write i.val o) ih

theorem price_eq (x : Refill.File F) (name : Mem ℕ) (i : Fin n) (o : ℕ) :
    (rekey x name).price n o i = x.price n o i := by
  induction o with
  | zero => rfl
  | succ o ih =>
    change (x.write i.val o ((rekey x name).cell i.val o)).2.1 =
      (x.write i.val o (x.cell i.val o)).2.1
    change ((rekey x name).cell i.val o).2.1 = (x.cell i.val o).2.1 at ih
    simp only [File.write]
    split <;> rw [ih]

theorem priority (u : Restitch.Priority x n) (name : Mem ℕ) :
    Restitch.Priority (rekey x name) n := by
  have fav (i : Fin n) (o : ℕ) :
      Restitch.favored (rekey x name) n i o = Restitch.favored x n i o := by
    induction o with
    | zero => rfl
    | succ o ih =>
      rw [Restitch.favored,Restitch.favored,ih]
      rfl
  have mass (i : Fin n) (o : ℕ) :
      Restitch.extent (rekey x name) n i o = Restitch.extent x n i o := by
    induction o with
    | zero => rfl
    | succ o ih =>
      rw [Restitch.extent,Restitch.extent,ih]
      rfl
  intro o h j l i w z y v t
  rw [fav] at z ⊢
  rw [mass,mass] at t
  rw [price_eq,price_eq] at y
  exact u o h j l i w z y v t

/-! Choose the current representative of each exposed pair, retaining a binary representative inside a hidden cell. -/
def sideName (root ν : Fin n → Fin n) (i : Fin n) :=
  if ν (root (ν i)) = ν i then root (ν i) else ν i

theorem old_side (root ν : Fin n → Fin n) (i : Fin n) (a : ∀ i, ν (ν i) = ν i) :
    ν (sideName root ν i) = ν i := by
  unfold sideName; split
  · assumption
  exact a i

theorem fibre (root : Fin n → Fin n) (a : ∀ i, ν (ν i) = ν i) :
    sideName root ν i = sideName root ν j ↔ ν i = ν j := by
  constructor
  · exact fun y => (old_side root ν i a).symm.trans
      ((congrArg ν y).trans (old_side root ν j a))
  intro h
  unfold sideName
  rw [h]

theorem restore (u : ∀ i, root i = root (ν i))
    (a : ∀ i, ν (ν i) = ν i) (i : Fin n) :
    root i = root (sideName root ν i) := by
  rw [u i,u (sideName root ν i),old_side root ν i a]

theorem visible (u : ∀ i, root i = root (ν i)) (h : ν (root i) = ν i) :
    sideName root ν i = root i := by
  rw [sideName,← u i,ite_eq_left h]

theorem label_id (τ : Reprice.Task (Ordinary.Name m S) n) :
    ∀ i, Recording.label τ (Recording.label τ i) = Recording.label τ i := by
  intro i
  simp [Recording.label]

theorem heard (root : Fin n → Fin n) (τ : Reprice.Task (Ordinary.Name m S) n) :
    ∀ i, sideName root (Recording.label τ) (sideName root (Recording.label τ) i) =
      sideName root (Recording.label τ) i :=
  fun i => (fibre root (label_id τ)).mpr (old_side _ _ i (label_id τ))

theorem neighbor (root : Fin n → Fin n) (τ : Reprice.Task (Ordinary.Name m S) n) :
    ∀ i, sideName root (Recording.label τ) i = i →
      ∃ k, sideName root (Recording.label τ) k = i ∧ k ≠ i := by
  intro i e
  have h : τ.fst (τ.name i) = i ∨ τ.snd (τ.name i) = i := (τ.pairs i rfl).imp Eq.symm Eq.symm
  rcases h with g|g
  · refine ⟨τ.snd (τ.name i),?_,fun u => τ.diff _ (g.trans u.symm)⟩
    exact ((fibre root (label_id τ)).mpr (by simp [Recording.label])).trans e
  refine ⟨τ.fst (τ.name i),?_,fun u => τ.diff _ (u.trans g.symm)⟩
  exact ((fibre root (label_id τ)).mpr (by simp [Recording.label])).trans e

/-! Build binary labels and a leaf key at the other leg of each represented input pair. -/
def raw (n : ℕ) (x : Refill.File F) (name : Mem ℕ) :=
  tab 0 n (fun i =>
    if name (x.root (name i)) = name i then x.root (name i) else name i)

def tips (m : ℕ) (b : Addr) (keys : Mem ℕ) :=
  tab 0 m (fun k => if keys (b.1 k) = b.1 k then b.2.1 (b.1 k) else b.1 k)

theorem raw_at (w : ∀ i : Fin n, x.root i.val = (root i).val)
    (u : ∀ i : Fin n, name i.val = (ν i).val) (i : Fin n) :
    raw n x name i.val = (sideName root ν i).val := by
  rw [raw,tab_in _ _ i.isLt,u,w,u]
  simp only [sideName,Fin.val_inj]
  split <;> rfl

theorem tips_at (a : Names (layout τ) b) (k : Fin m) (keys : Mem ℕ) :
    tips m b keys k.val =
      if keys (τ.fst (.inl k)).val = (τ.fst (.inl k)).val
      then (τ.snd (.inl k)).val else (τ.fst (.inl k)).val := by
  rw [tips,tab_in _ _ k.isLt,a.other,a.tip]
  rfl

theorem tip_name (loc : Names (layout τ) b)
    (u : ∀ i, name i.val = (sideName root (Recording.label τ) i).val) (k : Fin m) :
    name (tips m b name k.val) = (sideName root (Recording.label τ) (τ.fst (.inl k))).val := by
  rw [tips_at loc]
  split
  · rw [u]
    exact congrArg Fin.val ((fibre root (label_id τ)).mpr (by simp [Recording.label]))
  exact u _

theorem setup_pairs (e : x.width = n) (u : x.rows ≤ n)
    (q : n ≤ 4*(massOf (small n x.rows)+m+1)) (w : m ≤ n)
    (loc : Names (layout τ) b)
    (labels : ∀ i, name i.val = (sideName root (Recording.label τ) i).val)
    (prio : Restitch.Priority x n) :
    Restitch.Setup (rekey x name) m (tips m b name) (sideName root (Recording.label τ)) := by
  refine ⟨e,u,q,w,labels,?_,heard _ _,neighbor _ _,?_,priority prio name⟩
  · exact fun i j k h g => Phys.Reader.binary τ i j k
      ((fibre root (label_id τ)).mp h) ((fibre root (label_id τ)).mp g)
  intro i j t
  change name (tips m b name i.val) = name (tips m b name j.val) at t
  rw [tip_name loc labels,tip_name loc labels] at t
  have y := (fibre root (label_id τ)).mp (Fin.ext t)
  simpa [Recording.label] using congrArg τ.name y

end Bound

/-! Tabulate both sets of addresses with linear access cost. -/
section
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
namespace Bound

theorem pay_raw (a : ι → ℕ × Refill.File F × Mem ℕ)
    (q : Budget T) (h : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => raw (a i).1 (a i).2.1 (a i).2.2) T := by
  let X := ℕ × Refill.File F × Mem ℕ
  have y := Fixed.var (F:=F) (X:=X)
  have z := Fixed.var (F:=F) (X:=X × ℕ)
  have d := z.fst.snd.snd.get z.snd
  have e := z.fst.snd.fst.snd.get d
  exact y.fst.payTab (.num 0) (Fixed.by_test ((z.fst.snd.snd.get e).eq d) e d) a q h

theorem pay_tips (a : ι → ℕ × Addr × Mem ℕ)
    (q : Budget T) (h : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => tips (a i).1 (a i).2.1 (a i).2.2) T := by
  let X := ℕ × Addr × Mem ℕ
  have y := Fixed.var (F:=F) (X:=X)
  have z := Fixed.var (F:=F) (X:=X × ℕ)
  have d := z.fst.snd.fst.fst.get z.snd
  have e := z.fst.snd.fst.snd.fst.get d
  exact y.fst.payTab (.num 0) (Fixed.by_test ((z.fst.snd.snd.get d).eq d) e d) a q h

end Bound
end

end

end NR53.Branched.Rescan.Period
