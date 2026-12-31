import Rank2.Internal.RideEnd

/-! Growing a tree of prescribed color in a fixed tour order.
The proposed parent is chosen using just the tree edges so far. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m n : ℕ} {K : Type} [Field K] {W Z : Cells m K}
    {V S : Set (Fin m)} {l p q x y z t : Fin m} {u : Bool}
    {a b f : Fin m → Fin m}

def terrain (p q : Fin m) (b : Fin m → Fin m) (n : ℕ) := insert p (seen q b n)

def Climb (W : Cells m K) (u : Bool) (p q : Fin m) (b f : Fin m → Fin m) (n : ℕ) :=
  Color W u p q ∧ ∀ i : Fin m, i.val < n →
    f i ∈ terrain p q b i.val ∧ Color W u (f i) (b i)

abbrev Arc (n : ℕ) := Option (Fin n)

def start (p : Fin m) (f : Fin m → Fin m) (hn : n ≤ m) : Arc n → Fin m
  | none => p
  | some i => f (Fin.castLE hn i)

def stop (q : Fin m) (b : Fin m → Fin m) (hn : n ≤ m) : Arc n → Fin m
  | none => q
  | some i => b (Fin.castLE hn i)

theorem terrain_sub (p q : Fin m) (b : Fin m → Fin m) {j : ℕ} (h : j ≤ n) :
    terrain p q b j ⊆ terrain p q b n := by
  rintro _ (hx|hx|⟨i,hi,rfl⟩)
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inr ⟨i,hi.trans_le h,rfl⟩)

omit [Field K] in
theorem Tour.terrain (h : Tour (points W p) (V \ {p}) q a b) (hp : p ∈ V) (hn : n ≤ m) :
    Star.terrain p q b n ⊆ V :=
  Set.insert_subset hp (Set.Subset.trans (h.1.mono hn).sub Set.sdiff_subset)

omit [Field K] in
theorem Tour.final (h : Tour (points W p) (V \ {p}) q a b) (hp : p ∈ V) :
    Star.terrain p q b m = V := by
  rw [Star.terrain,h.2]
  ext i; by_cases he : i = p <;> simp [he,hp]

namespace Climb

theorem first (h : Color W u p q) (b f : Fin m → Fin m) : Climb W u p q b f 0 :=
  ⟨h,fun _ he => (Nat.not_lt_zero _ he).elim⟩

theorem arc (h : Climb W u p q b f n) (hn : n ≤ m) (e : Arc n) :
    start p f hn e ∈ terrain p q b n ∧ stop q b hn e ∈ terrain p q b n ∧
    Color W u (start p f hn e) (stop q b hn e) := by
  cases e with
  | none => exact ⟨.inl rfl,.inr (.inl rfl),h.1⟩
  | some i =>
    obtain ⟨he,hf⟩ := h.2 (Fin.castLE hn i) i.isLt
    exact ⟨terrain_sub _ _ _ (Nat.le_of_lt i.isLt) he,
      .inr (.inr ⟨Fin.castLE hn i,i.isLt,rfl⟩),hf⟩

theorem move (h : Climb W u p q b f n) (hn : n ≤ m)
    (he : ∀ e : Arc n, Color Z u (start p f hn e) (stop q b hn e)) :
    Climb Z u p q b f n :=
  ⟨he none,fun i hi => ⟨(h.2 i hi).1,he (some ⟨i.val,hi⟩)⟩⟩

theorem next (h : Climb W u p q b f l.val) (hx : x ∈ terrain p q b l.val)
    (he : Color W u x (b l)) : Climb W u p q b (Function.update f l x) (l.val+1) := by
  refine ⟨h.1,?_⟩
  intro i hi
  by_cases hh : i = l
  · subst i; rw [Function.update_self]; exact ⟨hx,he⟩
  · rw [Function.update_of_ne hh]; exact h.2 _ (by omega)

theorem propagate (h : Climb W u p q b f n)
    {P : Fin m → Prop} (hp : P p)
    (he : ∀ i ∈ terrain p q b n, ∀ j ∈ terrain p q b n, Color W u i j → P i → P j) :
    ∀ i ∈ terrain p q b n, P i := by
  have all (k : ℕ) (hk : k ≤ n) : ∀ i ∈ terrain p q b k, P i := by
    induction k with
    | zero =>
      rw [terrain,seen_zero]
      rintro i (rfl|hg)
      · exact hp
      rw [Set.mem_singleton_iff.mp hg]
      exact he _ (.inl rfl) _ (.inr (.inl rfl)) h.1 hp
    | succ k ih =>
      rintro i (hi|hi|⟨j,hj,rfl⟩)
      · exact ih (by omega) i (.inl hi)
      · exact ih (by omega) i (.inr (.inl hi))
      obtain ⟨ha,hb⟩ := h.2 j (hj.trans_le hk)
      have hh := terrain_sub p q b (by omega : j.val ≤ k) ha
      exact he _ (terrain_sub _ _ _ (by omega : k ≤ n) hh)
        _ (.inr (.inr ⟨j,hj.trans_le hk,rfl⟩)) hb (ih (by omega) _ hh)
  exact all n le_rfl

theorem connected (h : Climb W u p q b f n) : Spread (Color W u) (terrain p q b n) := by
  rintro S hs ⟨x,hx⟩ he
  have hp : p ∈ S := by
    by_contra hn
    exact h.propagate (P := fun i => i ∉ S) hn
      (fun _ hi _ _ hh hn hx => hn (he _ hx _ hi hh.rev)) _ (hs hx) hx
  exact Set.Subset.antisymm hs (fun _ hi => h.propagate (P := (· ∈ S)) hp
    (fun _ _ _ hj hh hx => he _ hx _ hj hh) _ hi)

end Climb
end Rank2.Internal.Star
