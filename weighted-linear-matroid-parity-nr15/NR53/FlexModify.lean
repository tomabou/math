import NR53.FlexBlocks
import NR53.FlexChange

/-! Invariant on held directions. Large parts use one common pivot on each side. Two-axis parts may retain arbitrary two-by-two coefficients. Extra rows remain unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}

structure At (n : ℕ) (p : Mem ℕ) (w i : ℕ) (a : Ray F) : Prop where
  padding : w ≤ i → a = site i
  fits : i < w → In w a
  members : p a.1.1 = p i ∧ p a.1.2 = p i
  clustered : Large n p i → Centered i (p i) a
  root : Large n p i → p i = i → a = site i

structure Holds (n m : ℕ) (p : Mem ℕ) (z : Frame F) : Prop where
  pos : 0 < m
  sub : m ≤ n
  rows : m ≤ z.1.1
  cols : n ≤ z.1.2
  charts : ∀ b, ∀ i < width z b, At n p (span m n b) i (side z b i)

theorem site_at : At n p w i (site i : Ray F) :=
  ⟨fun _ => rfl,site_in,⟨rfl,rfl⟩,fun _ => Or.inl rfl,fun _ _ => rfl⟩

theorem Holds.init (a : 0 < m) (l : m ≤ n) (r : m ≤ k) (c : n ≤ j) :
    Holds n m p (Online.init k j B) := by
  refine ⟨a,l,r,c,?_⟩
  intro b i e
  have h : side (Online.init k j B) b i = site i := by cases b <;> exact tab_in _ _ e
  rw [h];exact site_at

theorem Holds.small (h : Holds n m p z) (b : Bool) : span m n b ≤ n := by
  cases b;exact le_rfl;exact h.sub

theorem Holds.room (h : Holds n m p z) (b : Bool) : span m n b ≤ width z b := by
  cases b;exact h.cols;exact h.rows

theorem Holds.nonempty (h : Holds n m p z) : 0 < z.1.2 := (h.pos.trans_le h.sub).trans_le h.cols

theorem At.pair (h : At n p w k a) (l : w ≤ n) (r : k < w) (e : p k = p i)
    (d : ¬ Large n p i) (x : i < n) (y : j < n) (s : p j = p i) (u : i ≠ j) :
    WithinPair i j a := by
  have v := (small_iff x y s u).mp d
  exact ⟨v _ ((h.fits r).1.trans_le l) (h.members.1.trans e),
    v _ ((h.fits r).2.trans_le l) (h.members.2.trans e)⟩

theorem At.combined (d : ¬ Large n p k) (x : i < w) (y : j < w)
    (u : p i = p k) (v : p j = p k) (r : k < w) {a' : Ray F} {c₁ c₂ : F} :
    At n p w k (combine i j a a' c₁ c₂) :=
  ⟨fun l => (r.not_ge l).elim,fun _ => ⟨x,y⟩,⟨u,v⟩,
    fun e => (d e).elim,fun e => (d e).elim⟩

theorem At.tilted (c : Classes n p) (r : i < n) (e : i < w) (v : p i < w) (y : i ≠ p i)
    {d : F} : At n p w i (accumulate i (p i) a d) :=
  ⟨fun l => (e.not_ge l).elim,fun _ => ⟨e,v⟩,⟨rfl,c.fixed i r⟩,fun _ => centered_accumulated,
    fun _ x => (y x.symm).elim⟩

theorem At.absent (v : At n p w i a) (e : Large n p i) (h : w ≤ p i) : a = site i := by
  by_cases l : w ≤ i
  · exact v.padding l
  rcases v.clustered e with q|q
  · exact q
  have m := (v.fits (by omega)).2
  rw [q] at m
  exact ((show p i < w from m).not_ge h).elim

/-! The held representation is closed under a pair composition or a shear on either side. The shape invariant covers untouched test rows as well. -/
theorem Holds.set {L : Basis F} {Z : Windows.Pending.Board F} (h : Holds n m p z)
    (a : ∀ i < width z b, At n p (span m n b) i (L i)) :
    Holds n m p (setSide z b Z L) := by
  refine ⟨h.pos,h.sub,h.rows,h.cols,?_⟩
  intro c i d
  have k : width (setSide z b Z L) c = width z c := rfl
  rw [k] at d
  by_cases e : c = b
  · subst c
    rw [show side (setSide z b Z L) b = L by cases b <;> rfl]
    exact a i d
  have r : side (setSide z b Z L) c = side z c := by cases b <;> cases c <;> first | rfl | contradiction
  rw [r]
  exact h.charts _ _ d

theorem Holds.shear (h : Holds n m p z) (c : Classes n p) (x : i < span m n b)
    (y : p i < span m n b) (l : i ≠ p i) :
    Holds n m p (Held.shear z b i (p i) v) := by
  apply h.set
  intro j u
  by_cases a : j = i
  · subst j;rw [store_same]
    exact At.tilted c (x.trans_le (h.small b)) x y l
  rw [store_other _ _ a]
  exact h.charts _ _ u

theorem Holds.rotate (h : Holds n m p z) (x : i < span m n b) (y : j < span m n b)
    (l : p i = p j) (e : ¬Large n p i) (M : Block F) :
    Holds n m p (Held.rotate z b i j M) := by
  apply h.set
  intro k u
  by_cases a : k = j
  · subst k;rw [store_same]
    exact At.combined (mt (large_congr l).mpr e) x y l rfl y
  rw [store_other _ _ a]
  by_cases f : k = i
  · subst k;rw [store_same]
    exact At.combined e x y rfl l.symm x
  rw [store_other _ _ f]
  exact h.charts _ _ u

theorem Holds.pair (h : Holds n m p z) (c : Classes n p) (x : i < span m n b)
    (y : p i < span m n b) (l : i ≠ p i) (e : ¬Large n p i) :
    Admits z (localWord t b i (p i) v) ∧
    Holds n m p (update z (localWord t b i (p i) v)) := by
  have k := h.small b
  have a := c.fixed i (x.trans_le k)
  have f := x.trans_le (h.room b)
  have g := y.trans_le (h.room b)
  rw [local_update]
  exact ⟨local_admit f g l
    ((h.charts _ _ f).pair k x rfl e (x.trans_le k) (y.trans_le k) a l)
    ((h.charts _ _ g).pair k y a e (x.trans_le k) (y.trans_le k) a l),
    h.rotate x y a.symm e _⟩

theorem Holds.center (h : Holds n m p z) (c : Classes n p) (x : i < span m n b)
    (y : p i < span m n b) (l : i ≠ p i) (e : Large n p i) :
    Admits z (instr t b i (p i,v)) ∧ Holds n m p (update z (instr t b i (p i,v))) := by
  have a := c.fixed i (x.trans_le (h.small b))
  have f := x.trans_le (h.room b)
  have g := y.trans_le (h.room b)
  refine ⟨instr_valid h.nonempty f g (fun _ =>
    ⟨(h.charts b i f).clustered e,(h.charts b _ g).root ((large_congr a).mpr e) a⟩),?_⟩
  rw [step_frame]
  split
  · exact h
  exact h.shear c x y l

end NR53.Held.Online.Flex
