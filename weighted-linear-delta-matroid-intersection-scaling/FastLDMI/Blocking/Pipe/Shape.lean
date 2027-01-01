import FastLDMI.Blocking.Route.Raised

/-! Algebra of one-dimensional interfaces in a live prefix.
Positions outside a mask never contribute to a comparison. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

def Signal (L : Finset I) (x : I → K) := ∃ i ∈ L, x i ≠ 0

def Along (L : Finset I) (x y : I → K) := ∃ c : K, ∀ i ∈ L, y i = c * x i

def erase (U : Finset I) (x : I → K) (i : I) :=
  if i ∈ U then 0 else x i

structure Guide (A : I → I → K) (S L : Finset I) : Prop where
  upper : Tri A
  subset : S ⊆ L
  prior : ∀ i ∈ S, ∀ j ∈ L \ S, i < j
  field : ∀ i ∈ L \ S, Signal L (A i)

structure Dye (A : I → I → K) (S L U : Finset I) (p : I → K) : Prop where
  sub : U ⊆ L \ S
  lit : Signal (L \ U) p
  one : ∀ i ∈ U, Along (L \ U) p (A i)

omit [Fintype I]

omit [LinearOrder I] in
theorem Signal.mono (a : Signal L x) (m : L ⊆ T) : Signal T x := by
  obtain ⟨i,n,p⟩ := a
  exact ⟨i,m n,p⟩

omit [LinearOrder I] in
theorem Along.refl (L : Finset I) (x : I → K) : Along L x x :=
  ⟨1,fun _ _ => (one_mul _).symm⟩

omit [LinearOrder I] in
theorem Along.zero (a : ¬Signal L y) : Along L x y :=
  ⟨0,fun i t => by rw [zero_mul];exact by_contra (fun m => a ⟨i,t,m⟩)⟩

omit [LinearOrder I] in
theorem Along.sub (a : Along L x y) (l : T ⊆ L) : Along T x y := by
  obtain ⟨c,g⟩ := a
  exact ⟨c,fun _ m => g _ (l m)⟩

omit [LinearOrder I] in
theorem Along.chain (a : Along L x y) (b : Along L y z) : Along L x z := by
  obtain ⟨c,g⟩ := a
  obtain ⟨d,f⟩ := b
  exact ⟨d*c,fun i m => by rw [f _ m,g _ m,mul_assoc]⟩

omit [LinearOrder I] in
theorem Along.rev (a : Along L x y) (e : Signal L y) : Along L y x := by
  obtain ⟨c,g⟩ := a
  obtain ⟨i,m,v⟩ := e
  have k : c ≠ 0 := fun q => v (by rw [g _ m,q,zero_mul])
  exact ⟨c⁻¹,fun j p => by rw [g _ p,inv_mul_cancel_left₀ k]⟩

omit [LinearOrder I] in
theorem Along.lit (a : Along L x y) (e : Signal L y) : Signal L x := by
  obtain ⟨c,g⟩ := a
  obtain ⟨i,m,v⟩ := e
  exact ⟨i,m,fun q => v (by rw [g _ m,q,mul_zero])⟩

theorem Signal.erase (h : Signal (L \ U) x) : Signal L (Pipe.erase U x) := by
  obtain ⟨i,m,v⟩ := h
  obtain ⟨i,g⟩ := mem_sdiff.mp m
  exact ⟨_,i,by rwa [Pipe.erase,if_neg g]⟩

theorem Along.unmask (e : Along (L \ U) x y) : Along (L \ U) (erase U x) y := by
  obtain ⟨c,g⟩ := e
  exact ⟨_,fun i m => by rw [erase,if_neg (mem_sdiff.mp m).2,g _ m]⟩


end
end FastLDMI.Blocking.Route.Pipe
