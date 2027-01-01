import FastLDMI.Audit.Closures.Offset
import FastLDMI.Blocking.Init

/-!
# Carrying one scalar per column through the actual cursor refresh

The initialized array stores copies of the scalar offset zero. A flag
test uses the same pair/get program, followed by a scalar comparison
and the Boolean return in place of testing list nonemptiness.
-/
namespace FastLDMI.Audit.Intervals
open MM Blocking.Root
variable {K : Type} [Field K] [DecidableEq K] {m n k : ℕ}

abbrev Offsets (m n : ℕ) := Fin n → Offset m

def view (x : Offsets m n) : Tails m n := fun j => left (x j)

def init (K : Type) [Field K] [DecidableEq K] (m n : ℕ) :=
  (Term.tab Term.fst : Term K (Offset m) (Offsets m n)).run 0

theorem init_ok (K : Type) [Field K] [DecidableEq K] (m n : ℕ) :
    let u := init K m n
    (⟨view u.value,u.cost⟩ : Result (Tails m n)) =
      (Deck.cursors (K:=K) (n:=n)).run (List.finRange m) := by
  simp only [init,Term.run_eq,Deck.cursors_val]
  change Result.mk (fun _ => left (0 : Offset m)) _ = _
  rw [left_zero]
  rfl

def here (x : Offsets m n) (j : Fin n) :=
  let v := (Term.get Term.fst Term.snd : Term K (Offsets m n × Fin n) (Offset m)).run (x,j)
  Result.mk (decide (v.value.val < m)) (v.cost+(1+1)+1)

def flags (K : Type) [Field K] [DecidableEq K] (x : Offsets m n) :=
  let z := tabulate (Bound.given n) (here (K:=K) x)
  Result.mk z.value (1+z.cost)

theorem check (i : Offset m) : decide (i.val < m) = !(left i).isEmpty := by
  by_cases h : i.val < m
  · rw [left_ok i h];simp [h]
  rw [left_nil i h];simp [h]

theorem flags_ok (x : Offsets m n) :
    flags K x = (Refresh.flags (K:=K)).run (view x) := by
  have e : here (K:=K) x = fun j =>
      Result.mk (!(left (x j)).isEmpty) 9 := by
    funext j
    rw [←check]
    simp only [here,Term.run_eq]
    rfl
  rw [flags,e,tabulate_uniform,Term.run_eq,Refresh.flags_work]
  simp only [Result.mk.injEq]
  exact ⟨rfl,by unfold loopCost;omega⟩

def scan (b : Buffer K m n k) (live : Flags m) (x : Offsets m n) (j : Fin n) :=
  let y := seek Refresh.test (b,live,j) (x j)
  Result.mk y.value (4+1+y.cost+1)

theorem scan_ok (b : Buffer K m n k) (live : Flags m) (x : Offsets m n) (j : Fin n) :
    expose (scan b live x j) = Refresh.scan b live (view x) j := by
  rw [Refresh.scan,view,← seek_ok]
  rfl

def refresh (b : Buffer K m n k) (live : Flags m) (x : Offsets m n) :=
  let r := tabulate (Bound.given n) (scan b live x)
  let y := flags K r.value
  Result.mk (r.value,y.value) (1+r.cost+1+y.cost+2)

theorem refresh_ok (b : Buffer K m n k) (live : Flags m) (x : Offsets m n) :
    let u := refresh b live x
    Result.mk (view u.value.1,u.value.2) u.cost =
      Refresh.run b live (view x) := by
  have e := funext (scan_ok b live x)
  simp only [refresh,Refresh.run,tabulate_vary,flags_ok,← e,expose]
  rfl

end FastLDMI.Audit.Intervals
