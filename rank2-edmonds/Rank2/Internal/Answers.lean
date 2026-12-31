import Rank2.Internal.Dispatch

/-! Combining tests with unequal costs. The work is the sum of the
individual charges and a linear number of branch instructions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {K : Type} [Field K] [DecidableEq K] {m h w w' H W : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K} {g : Gauge K}
    {A : Wire} {I : Type} {x : A K} {need : Bool}
    {p q : Code A (Prediction m)} {P Q : Prop}

def Answers (g : Gauge K) (q : Code A (Prediction m)) (x : A K)
    (need : Bool) (a : Left m K) (C : Mid m K) (b : Right m K) (P : Prop) (w h : ℕ) :=
  Yields g q x (fun y => Verdict need a C b P y.1 y.2) w h

def chain (p q : Code A (Prediction m)) : Code A (Prediction m) :=
  .keep p (.cond (.seq .snd .fst) .snd (.seq .fst q))

namespace Answers

theorem weaken (hp : Answers g p x need a C b P w h) (hw : w ≤ W) (hh : h ≤ H) :
    Answers g p x need a C b P W H := Yields.weaken hp hw hh

theorem iff (hp : Answers g p x need a C b P w h) (he : P ↔ Q) :
    Answers g p x need a C b Q w h := by rwa [← he]

theorem empty (g : Gauge K) (x : A K) (need : Bool) (a : Left m K) (C : Mid m K)
    (b : Right m K) (hp : P) :
    Answers g (noWitness m) x need a C b P (1+m*3) 2 := by
  have h₀ := Cost.table (p := fun _ : Fin m => (Code.lit false : Code A _))
    (v := (0 : Fin m → K)) (fun _ => Cost.lit g x false)
  rw [Fintype.card_fin] at h₀
  exact ⟨_,(Cost.flag g x false).pair h₀,Or.inl ⟨rfl,hp⟩⟩

theorem chain (hp : Answers g p x need a C b P w h)
    (hq : Answers g q x need a C b Q w' h) (hx : Low g h A x) :
    Answers g (Cut.chain p q) x need a C b (P ∧ Q) (w+1+w') h := by
  obtain ⟨⟨s,v⟩,hc,he⟩ := hp
  have hs := Cost.snd (A := A) (B := Prediction m) x hc.low
  have ht := Tests.make hs.left (show s = true ↔ s = true from Iff.rfl)
  change Verdict _ _ _ _ _ s v at he
  rcases he with ⟨rfl,hP⟩|⟨rfl,hP,hv⟩
  · obtain ⟨⟨t,u⟩,hq,hQ⟩ := hq
    have hd := Cost.fst (B := A) (D := Prediction m) hx (false,v)
    refine ⟨_,(hc.keep (ht.neg Bool.false_ne_true (hd.seq hq))).weaken (by omega) (by omega),?_⟩
    rwa [and_iff_right hP]
  · exact ⟨_,(hc.keep (ht.pos rfl hs)).weaken (by omega) (by omega),
      .inr ⟨rfl,fun h => hP h.1,hv⟩⟩

def loop (p : I → Code A (Prediction m)) : List I → Code A (Prediction m)
  | [] => noWitness m
  | i::l => Cut.chain (p i) (loop p l)

theorem loop_ok {p : I → Code A (Prediction m)} {P : I → Prop} {w : I → ℕ}
    (hp : ∀ i, Answers g (p i) x need a C b (P i) (w i) h)
    (hx : Low g h A x) (hh : 2 ≤ h) (l : List I) :
    Answers g (loop p l) x need a C b (∀ i ∈ l, P i)
      ((l.map w).sum+l.length+(1+m*3)) h := by
  induction l with
  | nil =>
    exact (empty g x need a C b (by simp)).weaken (by simp) hh
  | cons i l ih =>
    rw [loop,List.map_cons,List.sum_cons,List.length_cons]
    exact (((hp i).chain ih hx).iff (by simp)).weaken (by omega) le_rfl

theorem all [Fintype I] {p : I → Code A (Prediction m)} {P : I → Prop} {w : I → ℕ}
    (hp : ∀ i, Answers g (p i) x need a C b (P i) (w i) h)
    (hx : Low g h A x) (hh : 2 ≤ h) :
    Answers g (loop p Finset.univ.toList) x need a C b (∀ i, P i)
      ((∑ i, w i)+Fintype.card I+(1+m*3)) h := by
  simpa using loop_ok hp hx hh Finset.univ.toList

theorem range {n : ℕ} {p : Fin n → Code A (Prediction m)} {P : Fin n → Prop} {w : Fin n → ℕ}
    (hp : ∀ i, Answers g (p i) x need a C b (P i) (w i) h)
    (hx : Low g h A x) (hh : 2 ≤ h) :
    Answers g (loop p (List.finRange n)) x need a C b (∀ i, P i)
      ((∑ i, w i)+n+(1+m*3)) h := by
  have he := loop_ok hp hx hh (List.finRange n)
  have hw : ((List.finRange n).map w).sum = ∑ i, w i := by
    rw [List.finRange,List.map_ofFn,List.sum_ofFn]
    rfl
  simpa only [hw,List.mem_finRange,forall_true_left,List.length_finRange] using he

end Answers
end Rank2.Internal.Cut
