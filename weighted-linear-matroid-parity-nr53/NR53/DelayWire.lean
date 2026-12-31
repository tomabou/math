import NR53.DelayPaced

/-! Composition propagates the reserve of the first evaluation to the second. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53
variable {F R X Y Z S : Type} [Field F] [DecidableEq F] {I J : Type*}

variable {a : I → X} {b : I → Y} {c : I → Z} {Q P : I → ℕ} {T U : I → ℝ}
namespace Paced

theorem pair (h : Paced F a b T Q) (g : Paced F a c T Q) :
    Paced F a (fun i => (b i,c i)) T Q := by
  obtain ⟨p,C,D,u⟩ := h
  obtain ⟨w,L,M,v⟩ := g
  refine ⟨.pair p w,C+L,D+M,fun i q K e r => ?_⟩
  rw [add_mul] at r
  obtain ⟨x,d,y,f⟩ := u i q K e (by omega)
  obtain ⟨z,k,s,t⟩ := v i _ K y (by omega)
  rw [Flow.run]
  refine ⟨congrArg₂ Prod.mk x z,⟨d,k⟩,s,?_⟩
  simp only [Nat.cast_add,add_mul]
  exact add_le_add f t

theorem seq (h : Paced F a b T Q) (g : Paced F b c T Q) : Paced F a c T Q := by
  obtain ⟨p,C,D,u⟩ := h
  obtain ⟨w,L,M,v⟩ := g
  refine ⟨.seq p w,C+L,D+M,fun i q K e r => ?_⟩
  rw [add_mul] at r
  obtain ⟨x,d,y,f⟩ := u i q K e (by omega)
  obtain ⟨z,k,s,t⟩ := v i _ K y (by omega)
  simp only [Flow.run,x]
  refine ⟨z,⟨d,k⟩,s,?_⟩
  simp only [Nat.cast_add,add_mul]
  exact add_le_add f t

theorem fst {d : I → Y × Z} (h : Paced F a d T Q) : Paced F a (fun i => (d i).1) T Q := by
  have v : Paid F d (fun i => (d i).1) T := Paid.input.fst
  exact h.seq (v.paced _)

theorem snd {d : I → Y × Z} (h : Paced F a d T Q) : Paced F a (fun i => (d i).2) T Q := by
  have v : Paid F d (fun i => (d i).2) T := Paid.input.snd
  exact h.seq (v.paced _)

theorem thenFixed (h : Paced F a b T Q) {f : Y → Z} (hf : Fixed F f) (ht : Budget T) :
    Paced F a (fun i => f (b i)) T Q := h.seq ((hf.paid b ht).paced _)

theorem thenPaid (h : Paced F a b T Q) (g : Paid F b c T) :
    Paced F a c T Q := h.seq (g.paced _)

theorem choose {t : I → Bool} {d : I → Y} (ht : Budget T)
    (test : Paced F a t T Q)
    (yes : Paced F (fun i : {i // t i = true} => a i) (fun i => b i) (fun i => T i) (fun i => Q i))
    (no : Paced F (fun i : {i // t i = false} => a i) (fun i => d i) (fun i => T i) (fun i => Q i)) :
    Paced F a (fun i => if t i then b i else d i) T Q := by
  obtain ⟨p,C,D,u⟩ := test
  obtain ⟨w,L,M,v⟩ := yes
  obtain ⟨s,N,A,h⟩ := no
  refine ⟨.branch p w s,C+1+L+N,D+M+A,fun i q K e r => ?_⟩
  simp only [add_mul] at r
  obtain ⟨x,f,y,g⟩ := u i q K e (by omega)
  have k := ht i
  have j : 1 ≤ T i*(1+K) := one_le_mul_of_one_le_of_one_le k (by simp)
  simp only [Flow.run,x]
  cases l : t i
  · obtain ⟨a',b',d',u'⟩ := h ⟨i,l⟩ _ K y (by change A*Q i ≤ K;omega)
    simp only [Bool.false_eq_true,ite_false]
    refine ⟨a',⟨f,b'⟩,d',?_⟩
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have a₀ : 0 ≤ (L:ℝ)*T i*(1+K) := by positivity
    linarith
  obtain ⟨a',b',d',u'⟩ := v ⟨i,l⟩ _ K y (by change M*Q i ≤ K;omega)
  simp only [ite_true]
  refine ⟨a',⟨f,b'⟩,d',?_⟩
  simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have a₀ : 0 ≤ (N:ℝ)*T i*(1+K) := by positivity
  linarith

end Paced

end NR53
