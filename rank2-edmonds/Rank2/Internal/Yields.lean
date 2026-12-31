import Rank2.Internal.Reduction

/-! Continuation-style searches.  A continuation pays its own cost,
and its precondition is required precisely when it is reached. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal

variable {A B D : Wire} {I K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {y : B K} {w w' W h h' H : ℕ}
    {p : Code A B} {R : D K → Prop} {q : Code A D} {S : D K → Prop}

def Yields (g : Gauge K) (q : Code A D) (x : A K) (R : D K → Prop) (w h : ℕ) : Prop :=
  ∃ z, Cost g q x z w h ∧ R z

def Tests (g : Gauge K) (p : Code A Flag) (x : A K) (P : Prop) (w h : ℕ) : Prop :=
  ∃ b, Cost g p x b w h ∧ (b = true ↔ P)

namespace Yields

theorem weaken (hq : Yields g q x R w h) (hw : w ≤ W) (hh : h ≤ H) : Yields g q x R W H := by
  obtain ⟨z,hz,hr⟩ := hq
  exact ⟨z,hz.weaken hw hh,hr⟩

theorem imp (hq : Yields g q x R w h) (hr : ∀ z, R z → S z) : Yields g q x S w h := by
  obtain ⟨z,hz,he⟩ := hq
  exact ⟨z,hz,hr z he⟩

theorem seq {q : Code B D} (hp : Cost g p x y w h) (hq : Yields g q y R w' h') :
    Yields g (.seq p q) x R (w+w') (max h h') := by
  obtain ⟨z,hz,hr⟩ := hq
  exact ⟨z,hp.seq hz,hr⟩

theorem keep {q : Code (Both A B) D} (hp : Cost g p x y w h)
    (hq : Yields g q (x,y) R w' h') :
    Yields g (.keep p q) x R (w+w') (max h h') := by
  obtain ⟨z,hz,hr⟩ := hq
  exact ⟨z,hp.keep hz,hr⟩

theorem cond {t : Code A Flag} {P : Prop} {r : Code A D} (ht : Tests g t x P w h)
    (hq : P → Yields g q x R w' h') (hr : ¬P → Yields g r x R w' h') :
    Yields g (.cond t q r) x R (w+(1+w')) (max h h') := by
  obtain ⟨b,hb,he⟩ := ht
  have hh : Yields g (if b then q else r) x R w' h' := by
    split
    · next h => exact hq (he.mp h)
    · next h => exact hr (he.not.mp h)
  obtain ⟨z,hz,he⟩ := hh
  exact ⟨z,hb.cond hz,he⟩

theorem seekList {p : I → Code A Flag} {q : I → Code A D} {r : Code A D}
    {T : I → Prop} (l : List I)
    (hp : ∀ i, Tests g (p i) x (T i) w h)
    (hq : ∀ i, T i → Yields g (q i) x R w' h)
    (hr : (∀ i ∈ l, ¬T i) → Yields g r x R w' h) :
    Yields g (Frag.seekList p q r l) x R (l.length*(w+1)+w') h := by
  induction l with
  | nil => simpa only [Frag.seekList,List.length_nil,zero_mul,zero_add] using hr (by simp)
  | cons i l ih =>
    rw [Frag.seekList,List.length_cons,Nat.succ_mul]
    have H := cond (hp i) (q := q i) (r := Frag.seekList p q r l)
      (w' := l.length*(w+1)+w') (h' := h)
      (fun hi => (hq i hi).weaken (Nat.le_add_left ..) le_rfl)
      (fun hi => ih (fun hl => hr (by simpa using And.intro hi hl)))
    exact H.weaken (by omega) (by simp)

theorem seek [Fintype I] [Online.Numbered I] {p : I → Code A Flag} {q : I → Code A D} {r : Code A D}
    {T : I → Prop}
    (hp : ∀ i, Tests g (p i) x (T i) w h)
    (hq : ∀ i, T i → Yields g (q i) x R w' h)
    (hr : (∀ i, ¬T i) → Yields g r x R w' h) :
    Yields g (Frag.seek p q r) x R (Fintype.card I*(w+1)+w') h := by
  simpa only [Frag.seek,Online.size_indices] using
    seekList (Merge.Formula.indices I) hp hq (fun h => hr (fun i => h i (by simp)))

end Yields

namespace Tests
variable {t : Code A Flag} {P : Prop}

theorem weaken (ht : Tests g t x P w h) (hw : w ≤ W) (hh : h ≤ H) :
    Tests g t x P W H := by
  obtain ⟨b,hb,he⟩ := ht
  exact ⟨b,hb.weaken hw hh,he⟩

theorem iff (ht : Tests g t x P w h) {Q : Prop} (he : P ↔ Q) :
    Tests g t x Q w h := by
  obtain ⟨b,hb,hp⟩ := ht
  exact ⟨b,hb,hp.trans he⟩

theorem every [Fintype I] [Online.Numbered I] {p : I → Code A Flag} {T : I → Prop}
    (hp : ∀ i, Tests g (p i) x (T i) w h) :
    Tests g (Frag.every p) x (∀ i, T i) (Fintype.card I*(w+2)+1) h := by
  unfold Tests at hp
  choose a ha he using hp
  obtain ⟨b,hb,hf⟩ := Cost.every ha
  exact ⟨_,hb,hf.trans (forall_congr' he)⟩

end Tests

end Rank2.Internal

