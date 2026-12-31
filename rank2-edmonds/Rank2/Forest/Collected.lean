import Rank2.Forest.Arrives

/-!
# Collecting static outcomes
The transformation applies independent fragments to one unchanged
register file. Every index is paid for separately. Sparse outcome maps
need no extra array scan after the tests.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run

variable {A : Wire} {I J K : Type} {V : I → Type} [Field K] [DecidableEq K]
    {g : Gauge K} {a : A K} {h w : ℕ}

abbrev Select (A : Wire) (I : Type) := Flow A (fun _ : I => A)

def Selects (g : Gauge K) (f : Select A I) (a : A K) (P : I → Prop) (w h : ℕ) :=
  Arrives g f a (fun i y => P i ∧ y = a) w h

variable {P Q : I → Prop} {R : J → Prop} {f : Select A I}

theorem Selects.change (hf : Selects g f a P w h) (hp : ∀ i, P i → Q i) :
    Selects g f a Q w h :=
  Arrives.change hf fun i _ hi => ⟨hp i hi.1,hi.2⟩

theorem Selects.weaken {v b : ℕ} (hf : Selects g f a P w h) (hw : w ≤ v) (hh : h ≤ b) :
    Selects g f a P v b := Arrives.weaken hf hw hh

theorem Selects.label {i : I} (hp : P i) : Selects g (Flow.label i) a P w h :=
  Arrives.label ⟨hp,rfl⟩

theorem Selects.map {k : I → J} (hf : Selects g f a P w h) (hp : ∀ i, P i → R (k i)) :
    Selects g (f.bind fun i => Flow.label (k i)) a R w h := by
  refine (Arrives.bind (v := 0) (b := 0) hf ?_).weaken (by omega) (by omega)
  rintro i _ ⟨hi,rfl⟩
  exact Arrives.label ⟨hp i hi,rfl⟩

theorem Selects.bind {v b : ℕ} {k : I → Select A J} (hf : Selects g f a P w h)
    (hp : ∀ i, P i → Selects g (k i) a R v b) :
    Selects g (f.bind k) a R (w+v) (max h b) := by
  refine Arrives.bind hf ?_
  rintro i _ ⟨hi,rfl⟩
  exact hp i hi

def Flow.gather [DecidableEq I] (f : ∀ i, Select A (V i)) :
    List I → Select A (∀ i, Option (V i))
  | [] => .label (fun _ => none)
  | i::l => (f i).bind fun y =>
    (gather f l).bind fun r => .label (Function.update r i (some y))

variable {F : ∀ i, Select A (V i)} {U : ∀ i, V i → Prop} {v : I → ℕ}

theorem Selects.gather [DecidableEq I] (l : List I)
    (hf : ∀ i ∈ l, Selects g (F i) a (U i) (v i) h) :
    Selects g (Flow.gather F l) a
      (fun r => ∀ i ∈ l, ∃ y, r i = some y ∧ U i y) (l.map v).sum h := by
  induction l with
  | nil => exact label (by simp)
  | cons i l ih =>
    rw [Flow.gather,List.map_cons,List.sum_cons]
    refine ((hf i (by simp)).bind (v := (l.map v).sum) (b := h) ?_).weaken le_rfl
      (max_le le_rfl le_rfl)
    intro y hy
    refine (ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))).map ?_
    intro r hr j hj
    by_cases he : j = i
    · subst j; exact ⟨y,by simp,hy⟩
    · rw [Function.update_of_ne he]
      exact hr j ((List.mem_cons.mp hj).resolve_left he)

open scoped Classical in
def Flow.collect [Fintype I] (f : ∀ i, Select A (V i)) : Select A (∀ i, V i) :=
  (Flow.gather f Finset.univ.toList).bind fun r =>
    if hr : ∀ i, (r i).isSome then Flow.label (fun i => (r i).get (hr i)) else Flow.fail

theorem Selects.collect [Fintype I] (hf : ∀ i, Selects g (F i) a (U i) (v i) h) :
    Selects g (Flow.collect F) a (fun r => ∀ i, U i (r i)) (∑ i, v i) h := by
  classical
  have hs := gather (F := F) (U := U) (v := v) Finset.univ.toList (fun i _ => hf i)
  rw [Finset.sum_map_toList] at hs
  unfold Flow.collect
  refine (hs.bind (v := 0) (b := 0) ?_).weaken (by simp) (by omega)
  intro r hr
  have ha (i) : (r i).isSome := by
    obtain ⟨y,hy,_⟩ := hr i (by simp)
    simp [hy]
  rw [dite_eq_left ha]
  refine label (fun i => ?_)
  obtain ⟨y,hy,hu⟩ := hr i (by simp)
  simpa [hy] using hu

end Rank2.Forest
