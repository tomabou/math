import FastLDMI.TS2.Clock.Split

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Clock

open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a b c n m l d r D C : ℕ} {δ : MM.Bank}

variable {E : ℕ} {Q : Msg a K} {U : Edits a K} {G : Surface a K}

variable {T S : Type} {op : Machine T S a K} {view : S → Surface a K}
    {L M : Queue T a K} {x y z : S} {j : Job T a K}

def one (L : Queue T a K) :=
  roll L Pulse.snd [] Buckets.join

theorem one_ok (L : Queue T a K) :
    (one L).Ensures (· = raw L) (3+mass L*12) := by
  classical
  induction L with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons j L ih =>
    obtain ⟨e,t⟩ := ih
    have c := Buckets.join_time j.2 (raw L)
    unfold one at e t
    unfold raw at c e
    simp only [one,roll,Pulse.Ensures,Pulse.snd,e,Buckets.join_val,mass_cons,load,raw,List.flatMap_cons]
    exact ⟨trivial,by omega⟩

variable {A B : Type}
def split : List A → List B → Pulse (List B × List B)
  | [],L => do let _ ← ref false;Pulse.join [] L
  | _::_,[] => do let _ ← ref true;let _ ← ref false;Pulse.join [] []
  | _::k,b::L => do
    let _ ← ref true
    let _ ← ref true
    let _ ← ref k
    let _ ← ref L
    let p ← split k L
    let x ← Pulse.fst p
    let y ← Pulse.snd p
    let z ← Pulse.cons b x
    Pulse.join z y

theorem split_ok (k : List A) (X Y : List B) (n : k.length = X.length) :
    (split k (X++Y)).Ensures (· = (X,Y)) (6+k.length*25) := by
  induction k generalizing X with
  | nil => simp only [List.length_nil,eq_comm,List.length_eq_zero_iff] at n;subst X;exact ⟨rfl,le_rfl⟩
  | cons j L ih =>
    cases X with
    | nil => simp at n
    | cons x X =>
      obtain ⟨e,t⟩ := ih X (by simpa using n)
      simp only [List.cons_append,split,Pulse.Ensures,bind_val,bind_time,Pulse.cons,Pulse.fst,Pulse.snd,
        e,Pulse.join,ref_time,List.length_cons]
      exact ⟨trivial,by omega⟩

end Clock

end
end FastLDMI.TS2
