import NR15.Run.Fork
import NR15.Run.Guard
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


def seek (f : X × ℕ → Bool) (x : X) : ℕ → ℕ
  | 0 => 0
  | i+1 => if f (x,i) then i+1 else seek f x i

variable {f : X × ℕ → Bool}
theorem seek_le (f : X × ℕ → Bool) (x : X) (n : ℕ) : seek f x n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ i ih => rw [seek]; split <;> omega

theorem seek_spec (f : X × ℕ → Bool) (x : X) (n : ℕ) :
    (0 < seek f x n → f (x,seek f x n - 1) = true) ∧
    ∀ j < n, f (x,j) = true → j < seek f x n := by
  induction n with
  | zero => simp [seek]
  | succ i ih =>
    rw [seek]
    split
    next e => exact ⟨fun _ => e,fun _ u _ => u⟩
    next e =>
      exact ⟨ih.1,fun j u t => ih.2 j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u)
        (fun v => e (v ▸ t))) t⟩

namespace Search
abbrev Data (X : Type) := (X × ℕ) × Bool
def test (s : Data X) := s.2 && decide (s.1.2 ≠ 0)
def next (s : Data X) : X × ℕ := (s.1.1,s.1.2-1)
def tick (s : Data X × Bool) : Data X :=
  if s.2 then (s.1.1,false) else (next s.1,true)
def fee (b : X → ℕ) (x : X) : ℝ := b x + 1
def step (f : X × ℕ → Bool) (b : X → ℕ) : Row (Data X) (Data X) :=
  fun x y t => test x = true ∧ tick (x,f (next x)) = y ∧ fee b x.1.1 = t
variable {b : X → ℕ}

theorem bill (h : Quick F (fun s : X × ℕ => b s.1) f) : Bill F (step f b) := by
  apply Bill.uniform
  intro I a u T r
  have e : Budget T := fun i => by rw [← (r i).2.2];exact le_add_of_nonneg_left (by positivity)
  exact ((Paid.input.pair ((show Fixed F (next (X:=X)) by circuit).paid a e |>.seq
    ((Paid.pull h fun i => next (a i)).mono fun i => (r i).2.2.le))).thenFixed
      (show Fixed F (tick (X:=X)) by circuit) e).congr fun i => (r i).2.1

theorem walk (f : X × ℕ → Bool) (b : X → ℕ) (x : X) (n : ℕ) :
    ∃ v t k, Walk (step f b) ((x,n),true) ((x,seek f x n),v) t k ∧
      k ≤ n ∧ test ((x,seek f x n),v) = false ∧
      t ≤ ((n-seek f x n:ℕ)+1:ℝ)*fee b x := by
  induction n with
  | zero =>
    exact ⟨true,0,0,.nil _,le_rfl,rfl,by unfold fee; positivity⟩
  | succ i ih =>
    rw [seek]
    split
    next h =>
      refine ⟨false,_,_,.one (t:=fee b x) ⟨rfl,?_,rfl⟩,by omega,rfl,by simp⟩
      change tick (((x,i+1),true),f (x,i)) = _
      rw [h];rfl
    next h =>
      obtain ⟨v,t,k,w,kk,m,r⟩ := ih
      refine ⟨v,_,_,.cons (t:=fee b x) ⟨rfl,?_,rfl⟩ w,by omega,m,?_⟩
      · change tick (((x,i+1),true),f (x,i)) = _
        simp [h,tick,next]
      rw [Nat.succ_sub (seek_le f x i),Nat.cast_succ]
      linarith
end Search



open Search
theorem Quick.seeked {b n : X → ℕ} (h : Quick F (fun s : X × ℕ => b s.1) f)
    (v : Fixed F n) :
    Quick F (fun x => (n x - seek f x (n x)+1)*(b x+1)) (fun x => seek f x (n x)) := by
  let D (x) := (n x - seek f x (n x)+1)*(b x+1)
  have r := Quick.unit D
  let a (x : X) := ((x,n x),true)
  have p := (bill h).stop (test:=test) (by circuit)
    (fun w => ⟨w.1,by rw [← w.2.2]; exact le_add_of_nonneg_left (by positivity)⟩)
  choose u t k w l e m using fun x => walk f b x (n x)
  have q := ((Fixed.var.pair v).pair (.bit (F:=F) true)).pair v
  exact ((q.paid id r).seq (p.paid (b:=fun x => ((x,seek f x (n x)),u x))
    (fun x => ⟨_,_,w x,l x,e x,by
      simp only [D,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      exact add_le_add_left (m x) _⟩))).fst.snd

end NR15.Run
