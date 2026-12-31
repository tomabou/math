import Rank2.Forest.Notice

/-! Reducing both fresh and saved discrepancies to a named pair and
one of the cached terminal columns. The saved probe is permitted to
vanish at some sites after new activations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Duo PairScan

structure Badge (m p : ℕ) where
  i : Fin m
  j : Fin m
  c : Channel p

variable {m p : ℕ} {K : Type} [Field K] {C : Mid m K} {R : EntryTable m p K}
    {v u : Probe p K} {a : Left m K} {B D S : Support m} {d : Badge m p}
    {k : Memo (Fin p) D S} {t : Bool} {b : Right m K}

def Board.mix (v u : Probe p K) : Channel p → Probe p K
  | .inl c => unitProbe c
  | .inr false => v
  | .inr true => u

theorem Board.mixture (C : Mid m K) (R : EntryTable m p K) (v u : Probe p K) (c : Channel p) :
    probe (Board.place C R v u) c = R * Board.mix v u c := by
  rcases c with c|(_|_)
  · rw [Board.mix,mul_unitProbe,Board.column]
  · exact Board.current
  · exact Board.start

def Badge.Valid (D : Support m) (P : Board m p K) (a : Left m K) (d : Badge m p) :=
  D d.i = true ∧ D d.j = true ∧ ¬Local a P.C (probe P d.c) (pairMask d.i d.j)

theorem Badge.Valid.bad {P : Board m p K} (hd : d.Valid D P a) (x : Fin m → K) :
    ¬Vanishes a P.C (probe P d.c) (pairMask d.i d.j) x :=
  fun hv => hd.2.2 hv.local_conditions

theorem Badge.Valid.mono {P : Board m p K} (hd : d.Valid D P a) (hh : Inside D B) :
    d.Valid B P a := ⟨hh _ hd.1,hh _ hd.2.1,hd.2.2⟩

namespace Circuit.Memo

def badge (t : Bool) (k : Memo (Fin p) D S) : Badge m p :=
  ⟨k.u,k.v,Board.port t k.full.c⟩

def outer (t : Bool) (B : Support m) (k : Memo (Fin p) D S) : Badge m p :=
  ⟨k.u,k.v,Board.port t (if B k.v then k.part.c else k.full.c)⟩

theorem badge_ok (hk : Saved a C (R * (if t then u else v)) R k) :
    (k.badge t).Valid D (Board.place C R v u) a := by
  refine ⟨k.first,k.second,?_⟩
  simp only [badge,← Board.ports]
  exact hk.full.local_bad

theorem outer_ok (hk : Saved a C (R * (if t then u else v)) R k) (hs : Apart S B) :
    (k.outer t B).Valid D (Board.place C R v u) (a * (1-mask B K)) := by
  refine ⟨k.first,k.second,?_⟩
  simp only [outer,← Board.ports]
  have hu := hs _ k.target
  intro hv
  cases he : B k.v
  · rw [ite_eq_right (show ¬B k.v = true by simp [he])] at hv
    refine hk.full.local_bad (local_rescale hv (fun _ h => h) (x := 1) (y := 1) ?_ (by simp))
    intro i hi
    rw [one_smul,row_complement]
    rcases pair_cases hi with rfl|rfl <;> simp [hu,he]
  · rw [ite_eq_left he] at hv
    refine hk.part.local_bad (local_rescale hv (fun _ h => h) (x := 1) (y := 1) ?_ (by simp))
    intro i hi
    rw [one_smul,row_complement,row_masked]
    have hv' := hs.symm _ he
    rcases pair_cases hi with rfl|rfl
    · simp [hu,k.target]
    · simp [hv',he]

theorem restore {P : Board m p K}
    {r : Fin m → Duo.KeyVec m (Channel p) Unit} {ρ : Option (Fin p) → Channel p}
    (ho : Observes P r a) (hρ : ∀ c, Forest.extend b (actual R) c = Duo.probe P (ρ c))
    (he : Clear P.read (k.guards ρ r)) : Saved a P.C b R k := by
  simp only [guards,clear_cons,Mark.test,Test.value_single] at he
  refine ⟨(failure_iff _).mpr ?_,(failure_iff _).mpr ?_⟩
  · rw [hρ,←localExpr_value _ (ho _) (ho _)]
    exact he.1
  · rw [hρ,←localExpr_value _ (ho.masked _ _) (ho.masked _ _)]
    exact he.2.1

end Circuit.Memo
end Rank2.Forest
