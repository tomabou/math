import Rank2.Internal.NajiSegment
import Rank2.Internal.NajiPentagon
import Rank2.Internal.NajiMirror

/-! Naji's theorem for prime graphs, via one-vertex extension of a diagram. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
variable {V : Type} {E : V → V → Prop} {v : V} {p m : Rest v → ℕ}
    {g : Rest v → Bit}

def place (v : V) (A : ℕ) (p : Rest v → ℕ) (i : V) :=
  if h : i ≠ v then stretch (p ⟨i,h⟩) else A

@[simp] theorem place_at (v : V) (A : ℕ) (p : Rest v → ℕ) : place v A p v = A := by
  simp [place]

theorem place_off {i : V} (A : ℕ) (p : Rest v → ℕ) (h : i ≠ v) :
    place v A p i = stretch (p ⟨i,h⟩) := dite_eq_left h

theorem place_injective {A : ℕ} (h : ∀ i, A ≠ stretch i) (f : Function.Injective p) :
    Function.Injective (place v A p) := by
  intro i j e
  by_cases iv : i = v
  · subst i
    rw [place_at] at e
    by_contra n
    rw [place_off _ _ (Ne.symm n)] at e
    exact h _ e
  by_cases jv : j = v
  · subst j
    rw [place_at,place_off _ _ iv] at e
    exact (h _ e.symm).elim
  rw [place_off _ _ iv,place_off _ _ jv] at e
  have eq : p ⟨i,iv⟩ = p ⟨j,jv⟩ := by unfold stretch at e; omega
  exact congrArg Subtype.val (f eq)

theorem Oriented.insert_word (r : Prime E)
    (q : Oriented (drop E v) (marked E v) p m g) : ∃ w, Word E w := by
  obtain ⟨A,B,h,ha,hb,hr⟩ := q.insert_chord
  let x := place v A p
  let y := place v B m
  have goal (i : V) (hi : i ≠ v) : E v i ↔ chord (x v) (y v) (x i) (y i) = 1 := by
    unfold x y
    rw [place_at,place_at,place_off _ _ hi,place_off _ _ hi,hr,test_one]
    rfl
  apply Diagram.word (p := x) (m := y)
  refine ⟨place_injective ha q.left,place_injective hb q.right,?_,?_⟩
  · intro i j
    unfold x y
    by_cases iv : i = v
    · subst i; rw [place_at]
      by_cases jv : j = v
      · subst j; rw [place_at]; exact h
      rw [place_off _ _ jv]; exact ha _
    rw [place_off _ _ iv]
    by_cases jv : j = v
    · subst j; rw [place_at]; exact (hb _).symm
    rw [place_off _ _ jv]
    have := q.apart ⟨i,iv⟩ ⟨j,jv⟩
    unfold stretch
    omega
  intro i j
  by_cases n : i = j
  · subst j; simp [r.irref]
  rw [and_iff_right (show i ≠ j from n)]
  by_cases iv : i = v
  · subst i; exact goal j (Ne.symm n)
  by_cases jv : j = v
  · subst j
    rw [r.swap,goal i iv]
    unfold x y
    rw [place_at,place_at,place_off _ _ iv,place_off _ _ iv,chord_switch (ha _) (ha _) (hb _) (hb _)]
  unfold x y
  rw [place_off _ _ iv,place_off _ _ iv,place_off _ _ jv,place_off _ _ jv,
    chord,stretch_span,stretch_span,← chord]
  exact (q.graph ⟨i,iv⟩ ⟨j,jv⟩).trans (and_iff_right (fun e => n (congrArg Subtype.val e)))

theorem Prime.word {X : Type} {G : X → X → Prop} {f : X → X → Bit}
    (p : Prime G) (s : Eqns G f 1) : ∃ w, Word G w := by
  have := p.finite
  by_cases h : Nat.card X = 5
  · obtain ⟨F,r,v,a,b,c,d,g⟩ := p.pentagon h
    exact (r.rev p).word (g.word (r.prime p))
  have hl := p.large
  obtain ⟨F,r,i,q⟩ := p.deletion (by omega)
  obtain ⟨t,u⟩ := r.transport p s
  obtain ⟨w,d⟩ := Prime.word q (u.restrict i)
  obtain ⟨a,b,g,k⟩ := orient (r.prime p) q u d.diagram
  exact (r.rev p).word (k.insert_word (r.prime p))
termination_by Nat.card X
decreasing_by
  have := card_rest i
  omega

theorem circle : Circle := by
  intro V E f h s
  exact h.word s

end Rank2.Internal.Naji
