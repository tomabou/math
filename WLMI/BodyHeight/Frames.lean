import WLMI.BodyHeight.Segment

/-! # Closure under the control structures of the erased language -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits Journal
variable {m u d n : ℕ} {w : Fin m → ℚ} {X Y U Z : Type} {x : V} {a b c : Twin.Tree}

namespace Clean

theorem tab {f : Fin n → Journal X} (h : ∀ i, Clean w u d (f i)) : Clean w u d (fill n f) := by
  induction n with
  | zero => rw [fill]; apply delay; apply empty_clean
  | succ n ih =>
    rw [fill]
    apply delay
    apply (h _).next
    intro y
    apply next (ih (fun i => h i.succ))
    intro; apply empty_clean

theorem series {f : Y → Journal (Z × Y)} (hf : ∀ x, Clean w u d (f x)) (n : ℕ) (x : Y) :
    Clean w u d (Journal.stream f n x) := by
  induction n generalizing x with
  | zero => rw [Journal.stream]; apply delay; apply empty_clean
  | succ n ih =>
    rw [Journal.stream]
    apply delay
    apply (hf _).next
    intro y
    apply (ih _).next
    intro; apply empty_clean

theorem down {f : Fin n → Y → Journal Y} (hf : ∀ i x, Clean w u d (f i x))
    (m : ℕ) (h : m ≤ n) (x : Y) : Clean w u d (Journal.countdown f m h x) := by
  induction m generalizing x with
  | zero => rw [Journal.countdown]; apply empty_clean
  | succ m ih =>
    rw [Journal.countdown]
    apply delay
    apply (hf _ _).next
    intro; apply ih

theorem unroll {f : U → List U → Y → Journal Y} (hf : ∀ z us x, Clean w u d (f z us x))
    (l : List U) (x : Y) : Clean w u d (Journal.unwind f l x) := by
  induction l generalizing x with
  | nil => rw [Journal.unwind]; apply delay; apply empty_clean
  | cons u us ih =>
    rw [Journal.unwind]
    apply delay
    apply (hf _ _ _).next
    exact ih

theorem loop {f : Y → Journal (Y ⊕ Z)} (hf : ∀ x, Clean w u d (f x)) (n : ℕ) (x : Y) :
    Clean w u d (repeatLog f n x) := by
  induction n generalizing x with
  | zero => rw [repeatLog]; apply delay; apply empty_clean
  | succ n ih =>
    rw [repeatLog]
    apply delay
    apply (hf _).next
    intro v
    cases v with
    | inl z => exact ih z
    | inr => apply delay; apply empty_clean

end Clean
open Clean

theorem Tame.branch (hc : Tame w u d c) (ha : Tame w u d a) (hb : Tame w u d b) :
    Tame w u d (.branch c a b) := by
  intro x
  rw [observe]
  apply (hc _).next
  intro t
  apply delay
  split
  · exact ha _
  · exact hb _

theorem Tame.option (hc : Tame w u d c) (ha : Tame w u d a) (hb : Tame w u d b) :
    Tame w u d (.option c a b) := by
  intro x
  rw [observe]
  apply (hc _).next
  intro t
  apply delay
  cases t.maybe
  · exact ha _
  · exact hb _

theorem Tame.sum (hc : Tame w u d c) (ha : Tame w u d a) (hb : Tame w u d b) :
    Tame w u d (.sum c a b) := by
  intro x
  rw [observe]
  apply (hc _).next
  intro t
  apply delay
  cases t.out
  · exact ha _
  · exact hb _

theorem Tame.table (hc : Tame w u d c) :
    Tame w u d (.table n c) := by
  intro x
  rw [observe]
  apply Clean.next
  · apply tab; intro; exact hc _
  · intro; apply empty_clean

theorem Tame.stream (ha : Tame w u d a) (hc : Tame w u d c) :
    Tame w u d (.stream n a c) := by
  intro x
  rw [observe]
  apply (ha _).next
  intro
  apply delay
  apply Clean.next
  · apply series
    intro
    apply (hc _).next
    intro; apply empty_clean
  · intro; apply empty_clean

theorem Tame.fold (ha : Tame w u d a) (hc : Tame w u d c) :
    Tame w u d (.fold n a c) := by
  intro x
  rw [observe]
  apply delay
  rw [Journal.fold]
  apply (ha _).next
  intro
  apply down
  intro i z
  exact hc _

theorem Tame.unwind (ha : Tame w u d a) (hb : Tame w u d b) (hc : Tame w u d c) :
    Tame w u d (.unwind a b c) := by
  intro x
  rw [observe]
  apply (ha _).next
  intro
  apply (hb _).next
  intro
  apply delay
  apply unroll
  intro u us z
  exact hc _

theorem Tame.repeatUntil (ha : Tame w u d a) (hc : Tame w u d c) :
    Tame w u d (.repeatUntil n a c) := by
  intro x
  rw [observe]
  apply (ha _).next
  intro
  apply delay
  apply Clean.next
  · apply Clean.loop
    intro
    apply (hc _).next
    intro; apply empty_clean
  · intro; apply empty_clean

end WLMI.BodyHeight
