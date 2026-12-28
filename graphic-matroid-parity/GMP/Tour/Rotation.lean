import GMP.Tour.Cycle

/-!
# Local cyclic orders at the vertices

The first V token names are the stationary vertex tokens. Every other
token is inserted immediately after the vertex at which it starts. This
choice is made once and is independent of the changing spanning tree.
-/

namespace GMP.Tour

def Injects (L : ℕ) (f : ℕ → ℕ) :=
  ∀ x < L, ∀ y < L, f x = f y → x = y

structure Rotation (V L : ℕ) (home rot : ℕ → ℕ) : Prop where
  size : V ≤ L
  vertices : ∀ x < V, home x = x
  fit : ∀ x < L, home x < V
  bound : ∀ x < L, rot x < L
  injective : Injects L rot
  stays : ∀ x < L, home (rot x) = home x
  localCycle : ∀ P : ℕ → Prop, (∀ t < L, P t → P (rot t)) →
    ∀ x < L, P x ↔ P (home x)

def splice (rot : ℕ → ℕ) (v t x : ℕ) :=
  if x = t then rot v else if x = v then t else rot x

variable {V L v t x y : ℕ} {home rot : ℕ → ℕ}

theorem splice_at (rot : ℕ → ℕ) (lt : v < t) :
    splice rot v t v = t := by simp [splice,lt.ne]

@[simp] theorem splice_last (rot : ℕ → ℕ) (v t : ℕ) :
    splice rot v t t = rot v := by simp [splice]

theorem splice_other (rot : ℕ → ℕ) (lt : x < t) (ne : x ≠ v) :
    splice rot v t x = rot x := by simp [splice,lt.ne,ne]

namespace Rotation

theorem initial (hv : ∀ x < V, home x = x) : Rotation V V home id :=
  ⟨le_rfl,hv,fun _ hx => (hv _ hx).trans_lt hx,fun _ hx => hx,
    fun _ _ _ _ eq => eq,fun _ _ => rfl,fun _ _ _ hx => by rw [hv _ hx]⟩

theorem splice_inj (r : Rotation V L home rot) (hv : v < L) :
    Injects (L+1) (splice rot v L) := by
  intro x hx y hy eq
  have max : ∀ z < L, rot z ≠ L := fun z hz => (r.bound z hz).ne
  unfold splice at eq
  split_ifs at eq with xt ytag yv xv <;> first
    | omega
    | exact r.injective _ (by omega) _ (by omega) eq
    | have := r.injective _ (by omega) _ (by omega) eq; omega
    | exact (max _ (by omega) eq).elim
    | exact (max _ (by omega) eq.symm).elim

theorem splice_cycle (r : Rotation V L home rot) (hv : home L < V)
    (P : ℕ → Prop) (closed : ∀ t < L+1, P t → P (splice rot (home L) L t)) :
    ∀ x < L+1, P x ↔ P (home x) := by
  have lt := hv.trans_le r.size
  have toNew : P (home L) → P L := by
    have link := closed _ (lt.trans (Nat.lt_succ_self _))
    rwa [splice_at rot lt] at link
  have back : P L → P (rot (home L)) := by
    have link := closed _ (Nat.lt_succ_self L)
    rwa [splice_last] at link
  have old : ∀ x < L, P x ↔ P (home x) := by
    apply r.localCycle
    intro x hx yes
    by_cases atHome : x = home L
    · subst x
      exact back (toNew yes)
    have same := closed x (by omega) yes
    rwa [splice_other rot hx atHome] at same
  intro x hx
  rcases (Nat.lt_succ_iff.mp hx).eq_or_lt with rfl|less
  · refine ⟨fun yes => ?_,toNew⟩
    have hit := (old _ (r.bound _ lt)).mp (back yes)
    rwa [r.stays _ lt,r.vertices _ hv] at hit
  exact old _ less

theorem grow (r : Rotation V L home rot) (hv : home L < V) :
    Rotation V (L+1) home (splice rot (home L) L) := by
  have lt := hv.trans_le r.size
  refine ⟨r.size.trans (Nat.le_succ _),r.vertices,?_,?_,r.splice_inj lt,?_,r.splice_cycle hv⟩
  · intro x hx
    rcases (Nat.lt_succ_iff.mp hx).eq_or_lt with rfl|less
    · exact hv
    exact r.fit _ less
  · intro x hx
    rcases (Nat.lt_succ_iff.mp hx).eq_or_lt with rfl|less
    · rw [splice_last]
      exact (r.bound _ lt).trans (Nat.lt_succ_self _)
    by_cases atHome : x = home L
    · rw [atHome,splice_at rot lt]
      exact Nat.lt_succ_self _
    rw [splice_other rot less atHome]
    exact (r.bound _ less).trans (Nat.lt_succ_self _)
  · intro x hx
    rcases (Nat.lt_succ_iff.mp hx).eq_or_lt with rfl|less
    · rw [splice_last,r.stays _ lt,r.vertices _ hv]
    by_cases atHome : x = home L
    · rw [atHome,splice_at rot lt,r.vertices _ hv]
    rw [splice_other rot less atHome,r.stays _ less]

theorem replace (r : Rotation V L home rot) {other : ℕ → ℕ} (eq : ∀ x < L, other x = rot x) :
    Rotation V L home other := by
  refine ⟨r.size,r.vertices,r.fit,fun x hx => (eq x hx).trans_lt (r.bound x hx),?_,?_,?_⟩
  · intro x hx y hy same
    rw [eq x hx,eq y hy] at same
    exact r.injective x hx y hy same
  · intro x hx
    rw [eq _ hx,r.stays _ hx]
  exact fun P closed => r.localCycle P (fun t ht yes => by rw [← eq _ ht]; exact closed _ ht yes)

end Rotation
end GMP.Tour
