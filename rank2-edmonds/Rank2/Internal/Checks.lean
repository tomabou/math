import Rank2.Internal.Principal

/-! A test may either establish a given fact or return a verified
transfer witness. The short-circuit combinator allows each subsequent
test to assume all the preceding facts. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut

abbrev Inspect (A : Wire) (m : ℕ) := Code A (Prediction m)

variable {A B : Wire} {K : Type} [Field K] [DecidableEq K] {m w t W h j H : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K} {g : Gauge K}
    {x : A K} {y : B K} {q r : Inspect A m} {P Q R : Prop}

def Checked (a : Left m K) (C : Mid m K) (b : Right m K) (P : Prop)
    (u : Prediction m K) :=
  (u.1 = false ∧ P) ∨ (u.1 = true ∧ Witness a C b u.2)

def Checks (g : Gauge K) (q : Inspect A m) (x : A K)
    (a : Left m K) (C : Mid m K) (b : Right m K) (P : Prop) (w h : ℕ) :=
  Yields g q x (Checked a C b P) w h

def chain (q r : Inspect A m) : Inspect A m :=
  .keep q (.cond (.seq .snd .fst) .snd (.seq .fst r))

namespace Checks

theorem weaken (hq : Checks g q x a C b P w h) (hw : w ≤ W) (hh : h ≤ H) :
    Checks g q x a C b P W H :=
  Yields.weaken hq hw hh

theorem imp (hq : Checks g q x a C b P w h) (hp : P → Q) :
    Checks g q x a C b Q w h :=
  Yields.imp hq fun _ h => h.imp (fun h => ⟨h.1,hp h.2⟩) id

theorem seq {p : Code A B} {r : Inspect B m} (hp : Cost g p x y t j)
    (hr : Checks g r y a C b P w h) :
    Checks g (.seq p r) x a C b P (t+w) (max j h) := Yields.seq hp hr

theorem keep {p : Code A B} {r : Inspect (Both A B) m} (hp : Cost g p x y t j)
    (hr : Checks g r (x,y) a C b P w h) :
    Checks g (.keep p r) x a C b P (t+w) (max j h) := Yields.keep hp hr

theorem pull {p : Code A B} {r : Inspect B m} (hr : Checks g r y a C b P w h)
    (hp : Peek g p x y) :
    Checks g (.seq p r) x a C b P w h := by
  obtain ⟨v,hv,e⟩ := hr
  exact ⟨_,hv.pull hp,e⟩

theorem cond {u : Code A Flag} (hu : Tests g u x Q t j)
    (hq : Q → Checks g q x a C b P w h) (hr : ¬Q → Checks g r x a C b P w h) :
    Checks g (.cond u q r) x a C b P (t+(1+w)) (max j h) :=
  Yields.cond hu hq hr

theorem seek {I : Type} [Fintype I] [Online.Numbered I] {u : I → Code A Flag} {q : I → Inspect A m}
    {T : I → Prop} (hu : ∀ i, Tests g (u i) x (T i) t h)
    (hq : ∀ i, T i → Checks g (q i) x a C b P w h)
    (hr : (∀ i, ¬T i) → Checks g r x a C b P w h) :
    Checks g (Frag.seek u q r) x a C b P (Fintype.card I*(t+1)+w) h :=
  Yields.seek hu hq hr

theorem next (hq : Checks g q x a C b P w h)
    (hr : P → Checks g r x a C b Q t j) :
    Checks g (chain q r) x a C b Q (w+(1+t)) (max h j) := by
  obtain ⟨v,hv,e⟩ := hq
  have hs := Peek.snd (A := A) (B := Prediction m) g x v
  unfold Checks chain
  refine (Yields.keep hv (Yields.cond (Tests.make (hs.left.cost (h := 0) trivial) Iff.rfl)
    (w' := t) (h' := max h j) ?_ ?_)).weaken (by omega) (by omega)
  · intro h
    rcases e with ⟨he,_⟩|h'
    · simp [h] at he
    exact ⟨v,(hs.cost hv.low).weaken (Nat.zero_le _) (le_max_left ..),.inr h'⟩
  · intro h
    rcases e with ⟨_,he⟩|⟨he,_⟩
    · exact ((hr he).pull (Peek.fst g x v)).weaken le_rfl (le_max_right ..)
    · exact (h he).elim

theorem both (hq : Checks g q x a C b P w h)
    (hr : P → Checks g r x a C b Q t j) :
    Checks g (chain q r) x a C b (P ∧ Q) (w+(1+t)) (max h j) :=
  hq.next fun hp => (hr hp).imp fun he => ⟨hp,he⟩

theorem pass (g : Gauge K) (x : A K) (hp : P) :
    Checks g (noWitness m) x a C b P (1+m*3) 2 := by
  have h₀ := Cost.table (p := fun _ : Fin m => (Code.lit false : Code A _))
    (v := (0 : Fin m → K)) (fun _ => Cost.lit g x false)
  rw [Fintype.card_fin] at h₀
  exact ⟨_,(Cost.flag g x false).pair h₀,.inl ⟨rfl,hp⟩⟩

theorem answer (hq : Yields g q x (RightAnswer true a C b) w h) :
    Checks g q x a C b (Vanishes a C b (Support.all m) 0) w h :=
  hq.imp (fun _ h => h.witness)

theorem finish (hq : Checks g q x a C b False w h) :
    Yields g q x (RightAnswer true a C b) w h :=
  Yields.imp hq fun _ h => .inr (by
    rcases h with ⟨_,h⟩|⟨h,he⟩
    · contradiction
    exact ⟨h,above he,fun _ => he⟩)

end Checks
end Rank2.Internal.Sack
