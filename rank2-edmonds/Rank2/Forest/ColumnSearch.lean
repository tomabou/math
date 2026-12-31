import Rank2.Forest.Boolean
import Rank2.Forest.ColumnSets

/-! Extract the nonzero row positions with a charged scan of every
row of a rectangular selected inverse. A row contributes at most
one label. No extra pivot labels are supplied to the continuation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Thin.Position

variable {I J K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype J]
    {A B : Wire} {g : Gauge K} {x : A K} {w v h b : ℕ}
    {t : J × I → Code A Flag} {f : J × I → Bool}

def search (t : J × I → Code A Flag) : List J → Select A (List J)
  | [] => .label []
  | j::l => (Flow.first (fun i => t (j,i)) Finset.univ.toList).bind fun u =>
    (search t l).bind fun a => .label (if u.isSome then j::a else a)

def found (f : J × I → Bool) (j : J) := decide (∃ i, f (j,i) = true)

omit [Fintype J] in
theorem present (f : J × I → Bool) (j : J) {u : Option I}
    (hu : Flows.Taken (fun i => f (j,i)) Finset.univ.toList u) :
    u.isSome = found f j := by
  cases u with
  | some i =>
    have he : ∃ i, f (j,i) = true := ⟨i,hu.2⟩
    simp [found,he]
  | none =>
    have he : ¬ ∃ i, f (j,i) = true := by
      rintro ⟨i,hi⟩
      exact Bool.false_ne_true ((hu i (by simp)).symm.trans hi)
    simp [found,he]

omit [Fintype J] in
theorem searched (ht : ∀ ji, Meets ((t ji).run (height g) x) (f ji) w h) (l : List J) :
    Selects g (search t l) x (fun s => s = l.filter (found f))
      (l.length*(Fintype.card I*(w+1))) h := by
  induction l with
  | nil => exact Selects.label rfl
  | cons j l ih =>
    rw [search,List.length_cons,Nat.succ_mul,add_comm]
    have hp := Selects.first (q:=fun i => t (j,i)) (l:=Finset.univ.toList)
      (F:=fun i => f (j,i)) (fun i _ => ht _)
    rw [Finset.length_toList,Finset.card_univ] at hp
    refine (hp.bind (v:=l.length*(Fintype.card I*(w+1))) (b:=h) ?_).weaken le_rfl
      (max_le le_rfl le_rfl)
    intro u hu
    refine ih.map ?_
    rintro _ rfl
    rw [present f j hu,List.filter_cons]

def select (t : J × I → Code A Flag) : Select A (Finset J) :=
  (search t Finset.univ.toList).bind fun a => .label a.toFinset

theorem selected (ht : ∀ ji, Meets ((t ji).run (height g) x) (f ji) w h) :
    Selects g (select t) x (fun S => S = nonzero f)
      ((Fintype.card J*Fintype.card I)*(w+1)) h := by
  have hr := searched ht Finset.univ.toList
  rw [Finset.length_toList,Finset.card_univ,←mul_assoc] at hr
  refine hr.map ?_
  rintro _ rfl
  ext j
  simp [found,nonzero]

def applyTo (t : J × I → Code A Flag) (k : Finset J → Code A B) : Code A B :=
  .keep .arg ((select t) A B (k ∅) fun s => .seq .snd (k s))

theorem apply_runs {k : Finset J → Code A B} {P : B K → Prop}
    (ht : ∀ ji, Meets ((t ji).run (height g) x) (f ji) w h)
    (hk : Runs g (k (nonzero f)) x P v b) :
    Runs g (applyTo t k) x P ((Fintype.card J*Fintype.card I)*(w+1)+v) (max h b) := by
  refine (Runs.after (w:=0) (h:=0) (z:=x) ⟨rfl,le_rfl,le_rfl⟩
    (Arrives.finish (b:=b) (v:=v) (selected ht) ?_)).weaken (by omega) (by omega)
  rintro _ _ ⟨rfl,rfl⟩
  obtain ⟨y,hy,hp⟩ := hk
  exact ⟨y,(seq_meets (w:=0) (b:=0) ⟨rfl,le_rfl,le_rfl⟩ hy).weaken
    (by omega) (max_le (Nat.zero_le _) le_rfl),hp⟩

end Thin.Position
end Rank2.Forest
