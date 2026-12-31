import Rank2.Forest.Prediction

/-! A stronger maintained edge invariant. Requiring both orientations in (14)
to be nonzero avoids splitting the rooted tree when an observed row is read.
Adding the main probe turns this invariant into actual witnesses for every
stored edge, including the edges of currently excluded trees. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {K H : Type} [Field K] {s B : Support m} {i j : Fin m}
    {a : Left m K} {C : Mid m K} {b : Right m K} {R : H → Right m K}

def extend (b : Right m K) (R : H → Right m K) : Option H → Right m K
  | none => b
  | some c => R c

theorem Tests.extend (h : Tests s a C b R) : Tests s a C b (Forest.extend b R) :=
  ⟨h.live,h.main,fun | none => h.main | some c => h.probes c⟩

def minor2 (c d : Right m K) (p q : Line m) := c p () * d q () - d p () * c q ()

def RankTwo (B : Support m) (R : H → Right m K) : Prop :=
  ∃ c d p q, B p.1 = true ∧ B q.1 = true ∧ minor2 (R c) (R d) p q ≠ 0

def OnLine (B : Support m) (b : Right m K) (R : H → Right m K) :=
  ∀ c, ∃ x : K, ∀ i, B i = true → col (R c) i = x • col b i

theorem OnLine.noRankTwo (h : OnLine B b R) : ¬RankTwo B R := by
  rintro ⟨c,d,⟨i,p⟩,⟨j,q⟩,hi,hj,hne⟩
  obtain ⟨x,hx⟩ := h c
  obtain ⟨y,hy⟩ := h d
  apply hne
  unfold minor2
  change col (R c) i p () * col (R d) j q () - col (R d) i p () * col (R c) j q () = 0
  rw [hx i hi,hx j hj,hy i hi,hy j hj]
  simp only [Matrix.smul_apply,smul_eq_mul]
  ring

namespace Tree
variable {T : Tree B}

theorem edge_ne (T : Tree B) (hi : B i = true) (hn : i ≠ T.root) : T.parent i ≠ i := by
  intro e
  have he := T.up i hi hn
  rw [e] at he
  omega

theorem Oriented.linked (h : T.Oriented C b) (R : H → Right m K) :
    T.Linked C (extend b R) := by
  intro i hi hn
  exact ⟨T.edge_ne hi hn,⟨none,none,(h i hi hn).1⟩,⟨none,none,(h i hi hn).2⟩⟩

theorem Oriented.all (h : T.Oriented C b) (hs : Inside B s) (ht : Tests s a C b R)
    (hi : B i = true) (ha : row a i ≠ 0) :
    ∀ j, B j = true → row a j ≠ 0 := (h.linked R).all hs ht.extend hi ha

theorem Oriented.onLine (h : T.Oriented C b) (hs : Inside B s) (ht : Tests s a C b R)
    (hi : B i = true) (ha : row a i ≠ 0) : OnLine B b R :=
  fun c => (h.linked R).line hs ht.extend (h.all hs ht hi ha) (some c)

theorem Oriented.predict (h : T.Oriented C b) (hs : Inside B s) (ht : Tests s a C b R) :
    ∃ x : K, ∀ i, B i = true → row a i = x • row (T.predicted C b) i :=
  (h.linked R).predict hs ht.extend

theorem Oriented.rank_exclude (h : T.Oriented C b) (hs : Inside B s)
    (ht : Tests s a C b R) (he : RankTwo B R) :
    ∀ i, B i = true → row a i = 0 := by
  intro i hi
  by_contra hn
  exact (h.onLine hs ht hi hn).noRankTwo he

theorem Oriented.block_exclude (h : T.Oriented C b) (hs : Inside B s)
    (ht : Tests s a C b R) (hi : B i = true) (he : Witness C R i i) :
    ∀ j, B j = true → row a j = 0 := by
  intro j hj
  by_contra hn
  exact h.all hs ht hj hn i hi (ht.forbid_self (hs i hi) he)

theorem Oriented.outer_exclude (h : T.Oriented C b) (hs : Inside B s)
    (ht : Tests s a C b R) (hi : B i = true) (hj : s j = true) (hij : i ≠ j)
    (he : Exterior C R i j) (hz : orient C b i j = 0 ∨ orient C b j i = 0) :
    ∀ k, B k = true → row a k = 0 := by
  intro k hk
  by_contra hn
  have hne := h.all hs ht hk hn i hi
  obtain ⟨hi',hj'⟩ := (ht.exterior (hs i hi) hj hij he).resolve_left hne
  exact hz.elim hi' hj'

theorem Oriented.failed_probe (h : T.Oriented C b) (hs : Inside B s)
    (ht : Tests s a C b R) (c : H) (hc : ¬ Local (T.predicted C b) C (R c) B) :
    ∀ i, B i = true → row a i = 0 :=
  (h.linked R).exclude hs ht.extend (some c) hc

/-- Given two columns witnessing rank at least two, it suffices to check
the predicted row on the main input and those two columns. -/
theorem Oriented.precheck (h : T.Oriented C b) (hl : Live B b) (he : RankTwo B R) :
    ∃ c, ¬ Local (T.predicted C b) C (extend b R c) B := by
  by_contra! hn
  have ht : Tests B (T.predicted C b) C b R :=
    ⟨hl,hn none,fun c => hn (some c)⟩
  exact (T.active h hl _ T.mem).1
    (h.rank_exclude (fun _ e => e) ht he _ T.mem)

end Tree
end Rank2.Forest
