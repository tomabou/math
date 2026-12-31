import Rank2.Certificate
import Rank2.Rules

/-!
# The deletion pass
Each attempt receives a fresh array. No array persistence is required.
The auxiliary state can carry an evaluated point and a compressed instance.
The postcondition of an attempt is needed only on masks differing by one bit.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Recovery
open Pencil Run
attribute [local irreducible] Pencil.rank

abbrev State (n p m : ℕ) (Z : Wire) :=
  Both (Data n p m) (Both Index (Both (Mask m) Z))
abbrev Initial (n p m : ℕ) (Z : Wire) :=
  Code (Data n p m) (Both Index Z)
abbrev Trial (n p m : ℕ) (Z : Wire) :=
  Code (Both (Data n p m) (Both (Mask m) Z)) (Both Index Z)
abbrev Output (m : ℕ) (Z : Wire) := Both Index (Both (Mask m) Z)

variable {n p m : ℕ} {Z : Wire} {K : Type} [Field K] [DecidableEq K]

def erased (i : Fin m) : Code (Mask m) (Mask m) :=
  .tab fun j => if j = i then .flag false else .atIdx .arg j

theorem erased_meets (h : K → ℕ) (i : Fin m) (s : Support m) :
    Meets ((erased i).run h s) (Support.drop s i) (4*m) 0 := by
  rw [show 4*m = Fintype.card (Fin m) * (2+2) by simp [Nat.mul_comm]]
  apply Code.tab_meets
  intro j
  by_cases he : j = i
  · simp [he, Support.drop, Code.run, Meets, Run.step]
  · simp [he, Support.drop, Code.atIdx, Code.run, Meets, Run.pure, Run.step]

def start (q : Initial n p m Z) : Code (Data n p m) (State n p m Z) :=
  q.keep (.pair .fst (.pair (.seq .snd .fst)
    (.pair (.tab fun _ => .flag true) (.seq .snd .snd))))

def attempt (q : Trial n p m Z) (i : Fin m) : Code (State n p m Z) (State n p m Z) :=
  let mk := ((Code.snd.seq .snd).seq .fst).seq (erased i)
  let runTrial := (.pair (.seq .fst .fst)
    (.pair .snd (.seq .fst (.seq .snd (.seq .snd .snd)))) : Code
      (Both (State n p m Z) (Mask m)) (Both (Data n p m) (Both (Mask m) Z)))
  let previous := Code.fst.seq (Code.fst : Code (Both (State n p m Z) (Mask m)) _)
  let r := previous.seq (.seq .snd .fst)
  let r' := Code.snd.seq (Code.fst : Code (Both Index Z) Index)
  let success := Code.pair (previous.seq .fst)
    (.pair r (.pair (.seq .fst .snd) (.seq .snd .snd)))
  mk.keep ((runTrial.seq q).keep (.cond (.le r r') success previous))

def solve (q : Initial n p m Z) (t : Trial n p m Z) :
    Code (Data n p m) (Output m Z) :=
  ((start q).seq (Code.loop (attempt t) (List.finRange m))).seq .snd

abbrev Valid (m : ℕ) (Z : Wire) (K : Type) := Support m → Z K → Prop

def Inv (a : Data n p m K) (good : Valid m Z K) (done : List (Fin m))
    (x : State n p m Z K) : Prop :=
  x.1 = a ∧ x.2.1 = rank a (Support.all m) ∧ rank a x.2.2.1 = x.2.1 ∧
  good x.2.2.1 x.2.2.2 ∧
  ∀ i ∈ done, x.2.2.1 i = true → rank a (Support.drop x.2.2.1 i) < x.2.1

def Starts (a : Data n p m K) (h : K → ℕ) (good : Valid m Z K)
    (q : Initial n p m Z) (w b : ℕ) : Prop :=
  ∃ z : Z K, Meets (q.run h a) (rank a (Support.all m),z) w b ∧ good (Support.all m) z

def Tries (a : Data n p m K) (h : K → ℕ) (good : Valid m Z K)
    (t : Trial n p m Z) (w b : ℕ) : Prop :=
  ∀ s z, rank a s = rank a (Support.all m) → good s z → ∀ i,
    ∃ z' : Z K, Meets (t.run h (a, Support.drop s i, z)) (rank a (Support.drop s i),z') w b ∧
      good (Support.drop s i) z'


variable {a : Data n p m K} {h : K → ℕ} {good : Valid m Z K}
    {q : Initial n p m Z} {t : Trial n p m Z} {w w' b : ℕ}

theorem start_inv (hs : Starts a h good q w b) :
    ∃ x, Meets ((start q).run h a) x (w + 3*m) b ∧ Inv a good [] x := by
  obtain ⟨z, hq, hz⟩ := hs
  refine ⟨(a,rank a (Support.all m),Support.all m,z), ?_,
    rfl, rfl, rfl, hz, by simp⟩
  rw [start, Code.run]
  have hs : Meets (Run.tab (fun _ : Fin m => Run.step true)) (Support.all m) (3*m) 0 := by
    rw [show 3*m = Fintype.card (Fin m) * (1+2) by simp [Nat.mul_comm]]
    apply Run.tab_meets
    exact fun _ => ⟨rfl, le_rfl, le_rfl⟩
  simp only [Code.run, Meets, bind_val, bind_work, bind_peak, Run.pure, hq.1, hs.1,
    add_zero, zero_add, Nat.max_zero, Nat.zero_max, true_and]
  exact ⟨Nat.add_le_add hq.2.1 hs.2.1, max_le hq.2.2 (hs.2.2.trans (Nat.zero_le _))⟩

def next (a : Data n p m K) (r : ℕ) (s u : Support m) (z z' : Z K) : State n p m Z K :=
  if r ≤ rank a u then (a,r,u,z') else (a,r,s,z)

theorem attempt_meets (r : ℕ) (s : Support m) (i : Fin m) (z z' : Z K)
    (ht : Meets (t.run h (a, Support.drop s i,z)) (rank a (Support.drop s i),z') w' b) :
    Meets ((attempt t i).run h (a,r,s,z)) (next a r s (Support.drop s i) z z')
      (4*m+(w'+2)) b := by
  have he := erased_meets h i s
  simp only [attempt, Code.run, Meets, bind_val, bind_work, bind_peak,
    Run.pure, Run.step, he.1, ht.1, zero_add, add_zero, Nat.max_zero,
    Nat.zero_max, next]
  by_cases hr : r ≤ rank a (Support.drop s i) <;> simp [hr, Run.bind] <;>
    exact ⟨Nat.add_le_add he.2.1 (Nat.add_le_add_right ht.2.1 _),
      he.2.2.trans (Nat.zero_le _), ht.2.2⟩


theorem attempt_inv (ht : Tries a h good t w' b) (l : List (Fin m))
    (x : State n p m Z K) (i : Fin m) (hx : Inv a good l x) :
    ∃ y, Meets ((attempt t i).run h x) y (4*m+(w'+2)) b ∧ Inv a good (i::l) y := by
  rcases x with ⟨a',r,s,z⟩
  change a' = a ∧ r = rank a (Support.all m) ∧ rank a s = r ∧ good s z ∧
    (∀ j ∈ l, s j = true → rank a (Support.drop s j) < r) at hx
  obtain ⟨ha, hr, hs, hg, hprev⟩ := hx
  subst a'
  obtain ⟨z',hz',hg'⟩ := ht s z (hs.trans hr) hg i
  refine ⟨_, attempt_meets r s i z z' hz', ?_⟩
  unfold next
  split
  · rename_i hle
    have hrk := (rank_mono a (Support.drop_le s i)).trans hs.le
    refine ⟨rfl, hr, Nat.le_antisymm hrk hle, hg', ?_⟩
    intro j hj hon
    rcases List.mem_cons.mp hj with rfl | hmem
    · simp at hon
    · exact lt_of_le_of_lt (rank_mono a (Support.drop_mono (Support.drop_le s i) j))
        (hprev j hmem (Support.of_true (Support.drop_le s i) hon))
  · rename_i hlt
    refine ⟨rfl, hr, hs, hg, ?_⟩
    intro j hj hon
    rcases List.mem_cons.mp hj with rfl | hmem
    · exact Nat.lt_of_not_ge hlt
    · exact hprev j hmem hon

def overhead (m w w' : ℕ) : ℕ := w + 3*m + m*(4*m+(w'+2))

/-- The support construction is a program, with its own elementary instructions
counted. A bound on peak heights can be passed through unchanged. -/
theorem solve_meets (hs : Starts a h good q w b) (ht : Tries a h good t w' b) :
    ∃ (s : Support m) (z : Z K),
      Meets ((solve q t).run h a) (rank a (Support.all m),s,z) (overhead m w w') b ∧
      good s z ∧ Optimal a s ∧ Witness a (rank a (Support.all m)) s := by
  obtain ⟨x,hi,hx⟩ := start_inv hs
  obtain ⟨y,hy,hY⟩ := Code.loop_meets (List.finRange m) (Inv a good) (attempt_inv ht) hx
  rcases hY with ⟨_,hr,hsr,hg,hdone⟩
  have ho : Optimal a y.2.2.1 := by
    refine ⟨hsr.trans hr, fun i hon => ?_⟩
    exact lt_of_lt_of_eq (hdone i (by simp) hon) hr
  refine ⟨_, _, ?_, hg, ho, ho.witness⟩
  have hsnd : Meets ((Code.snd : Code (State n p m Z) (Output m Z)).run h y)
      (rank a (Support.all m),y.2.2.1,y.2.2.2) 0 0 :=
    ⟨Prod.ext hr rfl, le_rfl, le_rfl⟩
  simpa [overhead, solve] using Code.seq_meets (Code.seq_meets hi hy) hsnd

end Rank2.Recovery
