import FastLDMI.Arms.TF.Rank

/-! # Linear denotation of the published script -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

variable {T : List (I × I)} {l : List (Label I K)}
    {F : Book V K l.length} {k : Fin l.length} {ρ : I → K}

def linear (v : I → V → K) : Term I K → V → K
  | .read i => v i
  | .mix a x b y => a • linear v x + b • linear v y

omit [LinearOrder I] [DecidableEq V] [Fintype I] in
theorem linear_dot (v : I → V → K) (r : V → K) (t : Term I K) :
    r ⬝ᵥ linear v t = t.val (row v r) := by
  induction t with
  | read => rfl
  | mix _ _ _ _ x y =>
    simp only [linear,dotProduct_add,dotProduct_smul,smul_eq_mul,x,y,Term.val]

omit [Fintype I] [LinearOrder I] in
theorem get_lead (m : ∀ j < k, (l.get j).2.f.val ρ = 0)
    (n : (l.get k).2.f.val ρ ≠ 0) : Leading ρ (l.get k) l := by
  induction l with
  | nil => exact Fin.elim0 k
  | cons x l ih =>
    obtain ⟨k,u⟩ := k
    cases k with
    | zero => exact .head n
    | succ i =>
      have y : i < l.length := Nat.lt_of_succ_lt_succ u
      exact .skip (m ⟨0,by simp⟩ (Nat.zero_lt_succ i))
        (ih (k := ⟨i,y⟩) (fun ⟨j,h⟩ z => m ⟨j+1,Nat.succ_lt_succ h⟩
          (Nat.succ_lt_succ z)) n)

structure Sheet (C : Board I K) (v : I → V → K) (d : I → Finset V)
    (l : List (Label I K)) (F : Book V K l.length) : Prop where
  arm : ∀ k, F.arm k = linear v (l.get k).2.f
  pick : ∀ k, ∃ w b, Replay (symbols C) (l.get k).2.stack ∅ 0 w b ∧
    F.pick k = decode d w (l.get k).1.2

omit [Fintype V] [Fintype I] in
theorem sheet_exists (u : Ordered (view (symbols C) 0))
    (v : I → V → K) (d : I → Finset V) (l : List (Label I K)) :
    ∃ F, Sheet C v d l F := by
  choose w b z using (fun k => Replay.terminates u (l.get k).2.stack ∅ 0)
  exact ⟨⟨fun k => linear v (l.get k).2.f,fun k => decode d (w k) (l.get k).1.2⟩,
    fun _ => rfl,fun k => ⟨_,_,z k,rfl⟩⟩

omit [Fintype I] in
theorem Sheet.dot (s : Sheet C v d l F) (r : V → K) (i : Fin l.length) :
    r ⬝ᵥ F.arm i = (l.get i).2.f.val (row v r) := by rw [s.arm,linear_dot]

omit [Fintype I] in
theorem Sheet.lead (s : Sheet C v d l F) (n : F.starts g k) :
    Leading (row v g) (l.get k) l :=
  get_lead (fun j h => by rw [← s.dot];exact n.1 _ h) (by rw [← s.dot];exact n.2)

theorem Sheet.rule (s : Sheet C v d l F) (p : Plan h B A v d L C T)
    (axis : Axis V) (z : Printed C T l) : F.Rule h B A := by
  refine ⟨p.slice.clean,p.active,z.count.trans_eq p.dim,?_,?_⟩
  · intro r m
    apply p.silent axis z
    intro x q
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp q
    rw [← s.dot];exact m i
  intro r i q
  obtain ⟨w,b,e,k⟩ := s.pick i
  rw [k]
  exact p.decode_lead axis z (s.lead q) e

end FastLDMI.Arms.TF
