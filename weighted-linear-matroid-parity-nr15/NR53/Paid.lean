import NR53.Loops
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Uniform big-O rules. The index type I can contain sizes, mathematical
parameters and proofs. Only the value a i is passed to the executable
program. In particular, the family index is never an oracle.
-/
set_option autoImplicit false
namespace NR53
variable {I J : Type*} {X Y Z F : Type} [Field F] [DecidableEq F]

def Paid (F : Type) [Field F] [DecidableEq F]
    (a : I → X) (f : I → Y) (T : I → ℝ) : Prop :=
  ∃ (p : Code F X Y) (C : ℕ), ∀ i, (p.run (a i)).1 = f i ∧
    ((p.run (a i)).2 : ℝ) ≤ C * T i

def Budget (T : I → ℝ) := ∀ i, 1 ≤ T i

variable {a : I → X} {b : I → Y} {c : I → Z} {T U : I → ℝ}

theorem Fixed.paid {f : X → Y} (h : Fixed F f) (a : I → X) (ht : Budget T) :
    Paid F a (fun i => f (a i)) T := by
  obtain ⟨C,p,hp⟩ := h
  refine ⟨p,C,fun i => ⟨(hp _).1,(Nat.cast_le.mpr (hp _).2).trans ?_⟩⟩
  exact le_mul_of_one_le_right (by positivity) (ht _)

theorem Computes.paid {f : X → Y} {u : X → ℕ} (h : Computes F f u)
    (a : I → X) (C : ℕ) (le : ∀ i, (u (a i) : ℝ) ≤ C * T i) :
    Paid F a (fun i => f (a i)) T := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,C,fun i => ⟨(hp _).1,(Nat.cast_le.mpr (hp _).2).trans (le _)⟩⟩

namespace Paid

theorem input : Paid F a a T := by
  exact ⟨.id,0,fun i => ⟨rfl,by simp [Code.run]⟩⟩

theorem pull {a' : J → X} {b' : J → Y} {T' : J → ℝ}
    (h : Paid F a' b' T') (j : I → J) :
    Paid F (fun i => a' (j i)) (fun i => b' (j i)) (fun i => T' (j i)) := by
  obtain ⟨p,C,hp⟩ := h
  exact ⟨p,C,fun i => hp (j i)⟩

theorem congr (h : Paid F a b T) {f : I → Y} (e : ∀ i, b i = f i) :
    Paid F a f T := by rw [← funext e]; exact h

theorem grow (h : Paid F a b T) (k : ℕ) (le : ∀ i, T i ≤ k * U i) :
    Paid F a b U := by
  obtain ⟨p,C,hp⟩ := h
  refine ⟨p,C*k,fun i => ⟨(hp _).1,(hp i).2.trans ?_⟩⟩
  rw [Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le i) (by positivity)

theorem mono (h : Paid F a b T) (le : ∀ i, T i ≤ U i) :
    Paid F a b U := h.grow 1 (by simpa using le)

theorem pair (h : Paid F a b T) (g : Paid F a c T) :
    Paid F a (fun i => (b i,c i)) T := by
  obtain ⟨p,C,hp⟩ := h
  obtain ⟨q,D,hq⟩ := g
  refine ⟨.pair p q,C+D,fun i => ⟨congrArg₂ Prod.mk (hp _).1 (hq _).1,?_⟩⟩
  simp only [Code.run,Nat.cast_add,add_mul]
  exact add_le_add (hp _).2 (hq _).2

theorem seq (h : Paid F a b T) (g : Paid F b c T) :
    Paid F a c T := by
  obtain ⟨p,C,hp⟩ := h
  obtain ⟨q,D,hq⟩ := g
  refine ⟨.seq p q,C+D,fun i => ?_⟩
  simp only [Code.run,(hp i).1,Nat.cast_add,add_mul]
  exact ⟨(hq _).1,add_le_add (hp _).2 (hq _).2⟩

theorem fst {d : I → Y × Z} (h : Paid F a d T) :
    Paid F a (fun i => (d i).1) T :=
  h.seq ⟨.fst,0,fun _ => ⟨rfl,by simp [Code.run]⟩⟩

theorem snd {d : I → Y × Z} (h : Paid F a d T) :
    Paid F a (fun i => (d i).2) T :=
  h.seq ⟨.snd,0,fun _ => ⟨rfl,by simp [Code.run]⟩⟩

theorem thenFixed (h : Paid F a b T) {f : Y → Z} (hf : Fixed F f) (ht : Budget T) :
    Paid F a (fun i => f (b i)) T := h.seq (hf.paid b ht)

theorem choose {t : I → Bool} {d : I → Y} (ht : Budget T) (test : Paid F a t T)
    (yes : Paid F (fun i : {i // t i = true} => a i) (fun i => b i) (fun i => T i))
    (no : Paid F (fun i : {i // t i = false} => a i) (fun i => d i) (fun i => T i)) :
    Paid F a (fun i => if t i then b i else d i) T := by
  obtain ⟨u,L,hu⟩ := test
  obtain ⟨p,C,hp⟩ := yes
  obtain ⟨q,D,hq⟩ := no
  refine ⟨.branch u p q,L+1+(C+D),fun i => ?_⟩
  simp only [Code.run,(hu i).1]
  have hT := ht i
  have hn : 0 ≤ T i := zero_le_one.trans hT
  have m : (((u.run (a i)).2 + 1 : ℕ) : ℝ) ≤ ((L+1 : ℕ) : ℝ) * T i := by
    push_cast
    rw [add_mul,one_mul]
    exact add_le_add (hu i).2 hT
  rw [Nat.cast_add (L+1),add_mul]
  cases e : t i
  · obtain ⟨eq,le⟩ := hq ⟨i,e⟩
    simp only [Bool.false_eq_true,ite_false,Nat.cast_add _ (q.run (a i)).2]
    exact ⟨eq,add_le_add m (le.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_left D C)) hn))⟩
  · obtain ⟨eq,le⟩ := hp ⟨i,e⟩
    simp only [ite_true,Nat.cast_add _ (p.run (a i)).2]
    exact ⟨eq,add_le_add m (le.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_add_right C D)) hn))⟩

end Paid
end NR53
