import FastLDMI.Arms.DNS.Witness
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Balanced tree of active columns

The physical leaf order never changes. A disabled column remains
in `cover`, and is removed from `live`. A branch caches the number
of leaves to its left and holds row-indexed classes and witnesses.
-/

inductive Seg (V : Type)
  | leaf (v : V) (on : Bool)
  | fork (width : ℕ) (C : Cells V) (f : V → Option V) (L R : Seg V)

namespace Seg
variable {C : Cells V} {f : V → Option V} {L R T : Seg V}

def cover : Seg V → List V
  | leaf x _ => [x]
  | fork _ _ _ L R => L.cover ++ R.cover

def live : Seg V → Finset V
  | leaf x on => if on then {x} else ∅
  | fork _ _ _ L R => L.live ∪ R.live

omit [DecidableEq V] in
theorem cover_pos (T : Seg V) : 0 < T.cover.length := by
  induction T <;> simp only [cover,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem mem_cover (a : x ∈ T.live) : x ∈ T.cover := by
  induction T with
  | leaf v on => cases on <;> simp_all [cover,live]
  | fork _ _ _ L R l r =>
    rw [live,mem_union] at a
    rw [cover,List.mem_append]
    exact a.imp l r

theorem apart (a : (L.cover ++ R.cover).Nodup) : Disjoint L.live R.live := by
  rw [List.nodup_append] at a
  exact disjoint_left.mpr (fun x p q => a.2.2 x (mem_cover p) x (mem_cover q) rfl)

inductive Ready (B : Matrix V V K) (s : Finset V) : ℕ → Seg V → Prop
  | leaf (n : ℕ) (v : V) (on : Bool) : Ready B s n (.leaf v on)
  | fork {n m : ℕ} {C : Cells V} {f : V → Option V} {L R : Seg V} :
    Ready B s n L → Ready B s n R → L.cover.length = m → (L.cover ++ R.cover).Nodup →
    C.Valid B s (L.live ∪ R.live) → Witness B s (L.live ∪ R.live) f →
    Ready B s (n+1) (.fork m C f L R)

theorem Ready.nodup (p : Ready B s n T) : T.cover.Nodup := by
  cases p with
  | leaf => simp [cover]
  | fork _ _ _ h => exact h

def pot (s : Finset V) (k : ℕ) : Seg V → ℕ
  | leaf _ _ => 0
  | fork _ C _ L R => 1000*C.credit s k + L.pot s k + R.pot s k

omit [DecidableEq V] in
theorem pot_bound (T : Seg V) (s : Finset V) (k : ℕ) :
    T.pot s k + 1000*s.card*k ≤ 1000*s.card*k*T.cover.length := by
  induction T with
  | leaf v on => simp [pot,cover]
  | fork _ C _ L R l r =>
    have p := C.credit_bound s k
    rw [pot,cover,List.length_append,mul_add]
    rw [mul_assoc 1000 s.card k] at *
    omega

variable [DecidableEq K]

def probe (B : Matrix V V K) (i : V) : Seg V → Measured (Option V)
  | leaf x on => ⟨if on ∧ B i x ≠ 0 then some x else none,
      steps [.read,.jump,.read,.read,.jump,.read,.read,.read,.jump,.read,.jump,.write,.write]⟩
  | fork _ _ f _ _ => ⟨f i,steps [.read,.jump,.read,.read,.read,.write]⟩

theorem Ready.probe (p : Ready B s n T) (a : i ∈ s) :
    Marked B T.live i (T.probe B i).result := by
  cases p with
  | leaf _ x on =>
    cases on
    · simp [Seg.probe,live,Marked]
    by_cases e : B i x = 0 <;> simp [Seg.probe,Marked,live,e]
  | fork _ _ _ _ _ w => exact w i a

def candidate (B : Matrix V V K) (L R : Seg V) (i : V) : Measured (Option V) :=
  let l := L.probe B i
  let r := R.probe B i
  ⟨prefer l.result r.result,
    l.time+r.time+steps [.read,.jump,.read,.jump,.read,.jump,.write,.write]⟩

omit [DecidableEq V] in
theorem candidate_time (B : Matrix V V K) (L R : Seg V) (i : V) :
    (candidate B L R i).time ≤ 34 := by
  cases L <;> cases R <;> simp [candidate,probe,steps]

def fill (B : Matrix V V K) (l : List V) (L R : Seg V) :=
  scatter (fun _ => none) (candidate B L R) l

theorem fill_time (B : Matrix V V K) (l : List V) (L R : Seg V) :
    (fill B l L R).time ≤ 3+44*l.length :=
  scatter_time _ _ l (n := 34) (fun i _ => candidate_time B L R i)

theorem Ready.fill {l : List V} (p : Ready B s n L) (q : Ready B s n R) (e : l.toFinset = s) :
    Witness B s (L.live ∪ R.live) (Seg.fill B l L R).result := by
  intro i a
  have y : i ∈ l := List.mem_toFinset.mp (e.symm ▸ a)
  rw [Seg.fill,scatter_at _ _ y]
  exact (p.probe a).prefer (q.probe a)

end Seg

end FastLDMI.Arms.DNS
