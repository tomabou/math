import WLMI.BodyHeight.Marks

/-! # Soundness of input-dependent operand checking on the actual observed trace -/
noncomputable section
namespace WLMI.BodyHeight.Mark
open History Twin WeightBits Journal
variable {S : V → Prop} {n : ℕ} {X Y U Z : Type} {x : V} {m : Mark}

def Good (S : V → Prop) (j : Journal X) := ∀ e ∈ j.events, Controlled S e

namespace Good

theorem empty_good (x : X) : Good S (.done x) := by
  intro e h
  cases h

theorem next {j : Journal X} {f : X → Journal Y} (h : Good S j)
    (g : ∀ y, Good S (f y)) : Good S (Journal.bind j f) := by
  intro e he
  rw [events_bind,List.mem_append] at he
  exact he.elim (h _) (g _ _)

theorem delay {f : Unit → Journal X} (m : ℕ) (h : Good S (f ())) :
    Good S (Journal.pay m f) := by
  intro e he
  rw [ev_delay] at he
  exact h e he

theorem tab {f : Fin n → Journal X} (h : ∀ i, Good S (f i)) : Good S (fill n f) := by
  induction n with
  | zero => rw [fill]; apply delay; apply empty_good
  | succ n ih =>
    rw [fill]
    apply delay
    apply (h _).next
    intro y
    apply next (ih (fun i => h i.succ))
    intro; apply empty_good

theorem series {f : Y → Journal (Z × Y)} (hf : ∀ x, Good S (f x)) (n : ℕ) (x : Y) :
    Good S (Journal.stream f n x) := by
  induction n generalizing x with
  | zero => rw [Journal.stream]; apply delay; apply empty_good
  | succ n ih =>
    rw [Journal.stream]
    apply delay
    apply (hf _).next
    intro y
    apply (ih _).next
    intro; apply empty_good

theorem down {f : Fin n → Y → Journal Y} (hf : ∀ i x, Good S (f i x))
    (m : ℕ) (h : m ≤ n) (x : Y) : Good S (Journal.countdown f m h x) := by
  induction m generalizing x with
  | zero => rw [Journal.countdown]; apply empty_good
  | succ m ih =>
    rw [Journal.countdown]
    apply delay
    apply (hf _ _).next
    intro; apply ih

theorem unroll {f : U → List U → Y → Journal Y} (hf : ∀ z us x, Good S (f z us x))
    (l : List U) (x : Y) : Good S (Journal.unwind f l x) := by
  induction l generalizing x with
  | nil => rw [Journal.unwind]; apply delay; apply empty_good
  | cons u us ih =>
    rw [Journal.unwind]
    apply delay
    apply (hf _ _ _).next
    exact ih

theorem loop {f : Y → Journal (Y ⊕ Z)} (hf : ∀ x, Good S (f x)) (n : ℕ) (x : Y) :
    Good S (repeatLog f n x) := by
  induction n generalizing x with
  | zero => rw [repeatLog]; apply delay; apply empty_good
  | succ n ih =>
    rw [repeatLog]
    apply delay
    apply (hf _).next
    intro v
    cases v with
    | inl z => exact ih z
    | inr => apply delay; apply empty_good

end Good
open WLMI.BodyHeight.Mark.Good

theorem checked (c : Twin.Tree) (h : Holds S m x) (hz : S (.real 0)) (hn : S (.nat 0))
    (hc : check c m) : Good S (observe c x) := by
  induction c generalizing m x with
  | atom a =>
    intro e he
    rw [atom_events,List.mem_singleton] at he
    subst e
    exact leaf_ok m a h hz hn hc
  | pair a b i j =>
    rw [check,Bool.and_eq_true] at hc
    intro e he
    rw [pair_events,List.mem_append] at he
    exact he.elim (i h hc.1 e) (j h hc.2 e)
  | seq a b i j =>
    rw [check,Bool.and_eq_true] at hc
    intro e he
    change e ∈ ev (.seq a b) x at he
    rw [ev_seq,List.mem_append] at he
    exact he.elim (i h hc.1 e) (j (propagate a h) hc.2 e)
  | branch c a b k i j =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at hc
    rw [observe]
    apply (k h hc.1.1).next
    intro v
    apply delay
    split
    · exact i h hc.1.2
    · exact j h hc.2
  | option c a b k i j =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at hc
    rw [observe]
    apply (k h hc.1.1).next
    intro v
    apply delay
    cases v.maybe
    · exact i h hc.1.2
    · exact j (m:=.pair m .any) ⟨h,trivial⟩ hc.2
  | sum c a b k i j =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at hc
    rw [observe]
    apply (k h hc.1.1).next
    intro v
    apply delay
    cases v.out
    · exact i (m:=.pair m .any) ⟨h,trivial⟩ hc.1.2
    · exact j (m:=.pair m .any) ⟨h,trivial⟩ hc.2
  | table n a i =>
    rw [check] at hc
    rw [observe]
    apply Good.next
    · apply tab
      intro k
      exact i (m:=.pair m .any) ⟨h,trivial⟩ hc
    · intro; apply empty_good
  | fold n a b i j =>
    rw [check,Bool.and_eq_true] at hc
    rw [observe]
    apply delay
    rw [Journal.fold]
    apply (i h hc.1).next
    intro
    apply down
    intro k z
    exact j (m:=.pair m .any) ⟨h,trivial⟩ hc.2
  | stream n a b i j =>
    rw [check,Bool.and_eq_true] at hc
    rw [observe]
    apply (i h hc.1).next
    intro
    apply delay
    apply Good.next
    · apply series
      intro z
      apply Good.next
      · exact j (m:=.pair m .any) ⟨h,trivial⟩ hc.2
      · intro; apply empty_good
    · intro; apply empty_good
  | repeatUntil n a b i j =>
    rw [check,Bool.and_eq_true] at hc
    rw [observe]
    apply (i h hc.1).next
    intro
    apply delay
    apply Good.next
    · apply Good.loop
      intro z
      apply Good.next
      · exact j (m:=.pair m .any) ⟨h,trivial⟩ hc.2
      · intro; apply empty_good
    · intro; apply empty_good
  | unwind c a b k i j =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true] at hc
    rw [observe]
    apply (k h hc.1.1).next
    intro
    apply (i h hc.1.2).next
    intro
    apply delay
    apply unroll
    intro u us z
    exact j (m:=.pair m .any) ⟨h,trivial⟩ hc.2
  | alarm n a i =>
    rw [observe]
    apply delay
    apply Good.next
    · intro e he
      obtain ⟨r,hr⟩ := watched (observe a x) n
      apply i h hc e
      rw [hr,List.mem_append]
      exact .inl he
    · intro; apply empty_good

variable {w : Fin n → ℚ} {u d : ℕ} {L : List Event} {c : Twin.Tree}

theorem join (r : List Event) (h : ∀ e ∈ r, Controlled (Level w u L d) e)
    (hs : Segment w u d L) : Segment w u d (L ++ r) := by
  induction r using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton l e ih =>
    rw [←List.append_assoc]
    apply (ih (fun x hx => h x (List.mem_append_left _ hx))).snoc
    intro a b
    rw [←List.append_assoc,List.append_assoc (a ++ L)]
    exact (h e (by simp)).mono (fun _ hv => hv.embed _ _)

theorem segment (hc : check c m) (h : Holds (Level w u L d) m x) (hs : Segment w u d L) :
    Segment w u d (L ++ ev c x) := by
  have hg := checked _ h (Level.seed .zero) (Level.seed (.nat 0 (Nat.zero_le _))) hc
  exact join _ hg hs

end WLMI.BodyHeight.Mark
