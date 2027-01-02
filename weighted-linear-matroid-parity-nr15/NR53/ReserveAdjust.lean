import NR53.ReserveProbe
import NR53.DelayedFinish

/-! A live cell points to a confirmed name. Reading two coordinates of its notice yields the exact corrected ray, with proved nonzero divisor. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j r s t l h : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}

namespace Current
variable (c : Current R p L σ)

include c

theorem parent_line (b : Delayed.Frame E M L σ) (a : Fin n)
    (h : (M (R.ofAxis a)).live) (e : stamp p j = (M (R.ofAxis a)).time) (k : Fin n) :
    Front.read p.1 (parent p j) k.val = (M (R.ofAxis a)).entry k := by
  have l : stamp p j ≠ 0 := by rw [e]; exact Nat.ne_of_gt h
  have r := c.notice_of l
  rw [e] at r
  exact congrFun (b.notice_unique r (b.parent _ h).issued) k

theorem denom (g : Delayed.Frame E M L σ) (v : R.permits M a)
    (e : stamp p j = (M (R.ofAxis a)).time) :
    Front.read p.1 (parent p j) (R.label M a).val ≠ 0 := by
  rw [c.parent_line g a v.1 e]
  exact g.nonzero v.1

theorem corrected (g : Delayed.Frame E M L σ) (v : R.permits M a)
    (e : stamp p j = (M (R.ofAxis a)).time) :
    denotes (adjust p a.val j (R.label M a).val) (R.ray M a) := by
  refine ⟨a,R.label M a,rfl,rfl,?_⟩
  simp only [adjust,c.parent_line g a v.1 e]
  rfl

end Current

/-! A forward and inverse stamp table for the same book. Both are updated exactly once per issue. Initial arrays have constant defaults. -/
section

abbrev Log (F : Type) := Pane F × Mem ℕ × ℕ

def startLog (x : Data F) : Log F :=
  ((x,(fun _ => (false,0,0)),fun _ => 0),fun _ => 0,2)

def appendLog (l : Log F) (u : Stick F) : Log F :=
  ((l.1.1,store l.1.2.1 u.1 (true,u.2),store l.1.2.2 u.1 l.2.2),
    store l.2.1 l.2.2 (u.1+1),l.2.2+1)

structure Written (R : Hubs D H) (l : Log F) (L : Posted F (Fin n)) (σ : Fin n → ℕ)
    (n₀ : ℕ) : Prop extends Current R l.1 L σ where
  back : ∀ i, L.used i → l.2.1 (σ i) = i.val+1
  source : l.2.1 1 = 0
  next : l.2.2 = n₀

theorem begin_log (x : Data F) (h : InputOK R x) :
    Written R (startLog x) Posted.nil (fun _ => 0) 2 :=
  ⟨⟨h,⟨fun _ => by simp [startLog,Posted.nil],fun _ v => False.elim v⟩,
    fun _ v => False.elim v,fun _ v => False.elim v⟩,fun _ v => False.elim v,rfl,rfl⟩

namespace Written
variable {o : Log F} (e : Written R o L σ t)
include e

theorem lookup (w : Notice D L σ j z) : stamp o.1 (o.2.1 j) = j := by
  rcases w with ⟨rfl,_⟩|⟨i,h,rfl,_⟩
  · rw [e.source];exact stamp_source
  rw [e.back _ h,e.stamp_used h]

theorem parent_key (g : Delayed.Frame E M L σ) (v : R.permits M a) :
    stamp o.1 (o.2.1 (M (R.ofAxis a)).time) = (M (R.ofAxis a)).time :=
  e.lookup (g.parent _ v.1).issued

theorem append (d : u.1 = a.val) (r : denotes u z)
    (c : ¬L.used a) (f : Fresh L σ t) :
    Written R (appendLog o u) (L.add a z) (Function.update σ a t) (t+1) := by
  obtain ⟨i,k,h,h',rfl⟩ := r
  have y : i = a := Fin.ext (h.symm.trans d)
  subst i
  refine ⟨⟨e.data,⟨?_,?_⟩,?_,?_⟩,?_,?_,by simp [appendLog,e.next]⟩
  · intro j
    by_cases w : j = a
    · subst j;simp [appendLog,d,Posted.add]
    · simp only [appendLog,d,store_other _ _ (Fin.val_ne_of_ne w),e.book.flag,Posted.add,
        w,false_or]
  · rintro j (rfl|v)
    · exact ⟨k,by simp [appendLog,d,h'],by simp only [appendLog,d,store_same,Posted.fresh]⟩
    · simp only [appendLog,d,store_other _ _ (show j.val ≠ a.val by
        intro he;exact c ((Fin.ext he : j = a) ▸ v)),L.same c v]
      exact e.book.matchV _ v
  · rintro j (rfl|v)
    · simp [appendLog,d,e.next]
    · have m : j ≠ a := by rintro rfl;exact c v
      simp only [appendLog,d,store_other _ _ (Fin.val_ne_of_ne m),stay c v,e.time _ v]
  · rintro j (rfl|v)
    · rw [Function.update_self];exact f.1
    · rw [stay c v];exact e.order _ v
  · rintro j (rfl|v)
    · simp [appendLog,d,e.next]
    · simp only [appendLog,e.next,stay c v,store_other _ _ (f.2 _ v).ne,e.back _ v]
  · simp only [appendLog,e.next,store_other _ _ f.1.ne,e.source]

end Written

end

end NR53.Reserve
