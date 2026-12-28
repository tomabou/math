import GMP.Shortcut.Run
import GMP.Screen.Bound

/-!
# Cost and correctness for arbitrary finite compositions

The extra two events of each attempted test are a binding and
a guard. On failure the input must be unchanged. Success requires
a maximum, while a provisional mask on failure can be discarded.
-/

namespace GMP.Shortcut

open GMP.Execution

def Admissible (f : Check) : Prop :=
  ∃ B : ℕ, ∀ (n m : ℕ) (G : Instance (Fin n) (Fin m)),
    ∃ (J : Finset (Fin m)) (b : Bool), (b = true → G.Maximum J) ∧
      (f.eval (GMP.encode G)).1 = ((GMP.encode G,GMP.mask J),b) ∧
      (f.eval (GMP.encode G)).2.length + 2 ≤ B * Screen.overhead n m

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

def Result (fs : List Check) : Outcome → Prop
  | .inl mask => mask.size = m ∧ G.Maximum (GMP.decode m mask)
  | .inr y => y = GMP.encode G ∧ ∀ f ∈ fs, (f.eval (GMP.encode G)).1.2 = false

theorem bounded {fs : List Check} (ok : ∀ f ∈ fs, Admissible f) :
    ∃ B : ℕ, ∀ (n m : ℕ) (G : Instance (Fin n) (Fin m)),
      Result G fs (probe fs (GMP.encode G)).1 ∧
        (probe fs (GMP.encode G)).2.length ≤ B * Screen.overhead n m := by
  induction fs with
  | nil =>
    exact ⟨0,fun _ _ _ => by simp [probe,Result]⟩
  | cons f fs ih =>
    obtain ⟨B,head⟩ := ok f List.mem_cons_self
    obtain ⟨C,tail⟩ := ih fun g h => ok g (List.mem_cons_of_mem _ h)
    refine ⟨B+C,?_⟩
    intro n m G
    obtain ⟨J,b,yes,val,charge⟩ := head n m G
    obtain ⟨more,price⟩ := tail n m G
    cases b
    · simp only [probe,val,Bool.false_eq_true,ite_false,List.length_append,
        List.length_cons,List.length_nil,Nat.add_mul]
      refine ⟨?_,by omega⟩
      generalize (probe fs (GMP.encode G)).1 = z at more ⊢
      cases z with
      | inl => exact more
      | inr =>
        refine ⟨more.1,?_⟩
        intro g member
        rcases List.mem_cons.mp member with rfl | h
        · exact congrArg Prod.snd val
        exact more.2 g h
    simp only [probe,val,ite_true,List.length_append,List.length_cons,List.length_nil,
      Result,size_mask,decode_mask,Nat.add_mul]
    exact ⟨⟨trivial,yes rfl⟩,by omega⟩

theorem result {fs : List Check} (ok : ∀ f ∈ fs, Admissible f) :
    Result G fs (probe fs (GMP.encode G)).1 := by
  obtain ⟨_,h⟩ := bounded ok
  exact (h n m G).1

theorem succeeds {fs : List Check} (ok : ∀ f ∈ fs, Admissible f)
    {f : Check} (hf : f ∈ fs) (yes : (f.eval (GMP.encode G)).1.2 = true) :
    ∃ a, (probe fs (GMP.encode G)).1 = .inl a := by
  have h := result G ok
  cases e : (probe fs (GMP.encode G)).1 with
  | inl a => exact ⟨a,rfl⟩
  | inr x =>
    rw [e] at h
    exact False.elim (Bool.false_ne_true ((h.2 f hf).symm.trans yes))

end GMP.Shortcut
