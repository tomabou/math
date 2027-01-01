import FastLDMI.OrderTape.Indices

/-! # Two paid list scans per instruction -/
open LDMI Finset
namespace FastLDMI.OrderTape
open Arbor Unroll TimeSplit Response Pulse
variable {V K : Type} [DecidableEq V] {k : ℕ} {s : Fin k → Event V K}

def select (take : Bool) (C : Finset V) (l r : List V) : Pulse (List V) :=
  roll l (fun i => do
    let b ← bit C i
    let u ← test take (fun _ => ref b) (fun _ => Pulse.xor b true)
    Pulse.join i u) r fun x t => do
      let i ← fst x
      let w ← snd x
      test w (fun _ => Pulse.cons i t) (fun _ => ref t)

theorem select_val (take : Bool) (C : Finset V) (l r : List V) :
    (select take C l r).val =
    l.filter (fun i => if take then decide (i ∈ C) else !decide (i ∈ C)) ++ r := by
  rw [select,roll_val]
  simp only [bind_val,Pulse.join,test_val,ref_val,bit,fst,snd,Pulse.xor,Pulse.cons]
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons,ih,List.filter_cons]
    by_cases u : i ∈ C <;> cases take <;> simp [u]

theorem select_time (take : Bool) (C : Finset V) (l r : List V) :
    (select take C l r).time ≤ 3+l.length*33 := by
  apply roll_le (n:=14) (m:=13)
  · intro i
    simp only [bind_time,bit,Pulse.join,test_time,ref_time,Pulse.xor]; split <;> decide
  intro i t; simp only [bind_time,fst,snd,test_time,Pulse.cons,ref_time]; split <;> decide

def partition (s : Fin k → Event V K) (i : Fin k) (l : List V) :=
  do
  let a ← read s i
  let q ← ref a.scope
  let z ← select false q l []
  select true q l z

theorem partition_val (s : Fin k → Event V K) (i : Fin k) (l : List V) :
    (partition s i l).val = sortBy (s i).scope l := by
  simp [partition,Pulse.read,select_val,sortBy]

theorem partition_time (s : Fin k → Event V K) (i : Fin k) (l : List V) :
    (partition s i l).time ≤ 13+l.length*66 := by
  have u := select_time false (s i).scope l []
  have v := select_time true (s i).scope l (select false (s i).scope l []).val
  simp only [partition,bind_time,ref_time,ref_val,Pulse.read]
  omega

def order (d : Axis V) (s : Fin k → Event V K) :=
  steps d.indices (partition s) k le_rfl

theorem bound (d : Axis V) (s : Fin k → Event V K) {t : ℕ} (c : t ≤ k) :
    let x := steps d.indices (partition s) t c
    x.val.Perm d.indices ∧ x.time ≤ 3+t*(22+d.len*66) := by
  induction t with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    exact ⟨List.Perm.refl _,le_rfl⟩
  | succ t ih =>
    let i : Fin k := ⟨t,c⟩
    obtain ⟨u,v⟩ := ih (Nat.le_of_succ_le c)
    dsimp only
    rw [steps_succ _ _ i,partition_val]
    refine ⟨(permutation _ _).trans u,?_⟩
    have e := partition_time s i (steps d.indices (partition s) t (Nat.le_of_succ_le c)).val
    rw [u.length_eq,← Axis.len] at e
    rw [steps,Nat.succ_mul]
    simp only [bind_time,ref_time,ref_val,plus,i] at *
    omega

theorem convex [Fintype V] [Field K] {P : Input V K} {D : Finset V} (w : Path P D s)
    (d : Axis V) : ∀ i, Interval (order d s).val (s i).scope := by
  have h := steps_induction d.indices (partition s) (fun t l =>
      ∀ i : Fin k, i.val < t → Interval l (s i).scope) (fun _ c => (Nat.not_lt_zero _ c).elim)
    (fun j l p i v => by
      rw [partition_val]
      rcases (show i ≤ j from Nat.le_of_lt_succ v).eq_or_lt with rfl|t
      · exact sorted _ _
      exact retain (p i t) (fun _ _ a b => w.consistent t a b)) (le_refl k)
  exact fun i => h i i.isLt

end FastLDMI.OrderTape
