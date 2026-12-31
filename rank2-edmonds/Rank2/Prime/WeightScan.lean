import Rank2.Prime.WeightLabel

/-! Collecting the results of all five pair tests and decoding the first failure. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w : ℕ}
    {A B : Wire} {x : A K} {W : Cells m K}
namespace Weight
open Atomic
variable {i j k v : Fin m} {p : Fin m → Fin m} {z : Fin d → K}
open Rank2.Internal.Star.Scout
open BoolMM
variable {r : Rule} {q : Gate} {L : Library d m} {B₀ : Polynomial ℕ}
variable {T : Prop}

def Report (r : Rule) (W : Cells m K) (T : Prop) (y : Result m K) :=
  (y.1 = true → r.Bad W y.2.1 y.2.2.1 y.2.2.2) ∧ (y.1 = false → T)


omit [DecidableEq K] in
theorem smallResult (g : Gauge K) (y : Result m K) : Low g 0 (Result m) y :=
  ⟨trivial,trivial,trivial,trivial⟩

abbrev SetW (m : ℕ) := Table Gate (Result m)

def success (i j k : SelectV A m) : Code A (Result m) :=
  .pair (.flag true) (.pair i (.pair j k))

def line (m : ℕ) (q : Gate) : Code (SetW m) (Result m) := .atIdx .arg q

def marked (m : ℕ) (r : Rule) (q : Gate) : Code (SetW m) Flag :=
  if q.active r then .seq (line m q) .fst else .flag false

def returnAt (m : ℕ) (q : Gate) : Code (SetW m) (Result m) :=
  let u := (line m q).seq .snd
  let i := u.seq .fst
  let j := (u.seq .snd).seq .fst
  let k := (u.seq .snd).seq .snd
  match q with
  | .twins => success i k j
  | .near => success j k i
  | _ => success i j k

def choose (o : Fin m) (r : Rule) : Code (SetW m) (Result m) :=
  Frag.seek (marked m r) (returnAt m) (word false o o o)

def chooseW := Fintype.card Gate * 4 + tariff

theorem choose_ok (hc : Control r W v p) (o : Fin m) (g : Gauge K)
    (y : SetW m K) (hy : ∀ q : Gate, Found (q.bad r W v p) (y q)) :
    Yields g (choose o r) y (Report r W (Covers r W v)) chooseW (roof tariff 0) := by
  have hl : Low g 0 (SetW m) y := fun q => smallResult g (y q)
  have ht (q : Gate) : Tests g (marked m r q) y (q.active r = true ∧ (y q).1 = true)
      3 (roof tariff 0) := by
    rw [marked]
    split
    · next h =>
      exact Tests.make (((Cost.arg hl).get q).left.weaken (by decide) (Nat.zero_le _))
        (by simp [h])
    · next h =>
      exact Tests.make ((Cost.flag g y false).weaken (by decide) (Nat.zero_le _))
        (by simp [h])
  refine Yields.seek ht ?_ ?_
  · intro q hq
    have he := hc.detects q hq.1 ((hy q).1 hq.2)
    refine ⟨_,cost hl ?_ rfl,?_,?_⟩
    · cases q <;> simp only [returnAt,line,success,Code.atIdx,cap,tariff] <;> decide
    · cases q <;> exact fun _ => he
    · cases q <;> exact fun h => Bool.noConfusion h
  intro hn
  refine ⟨_,(word_ok g y false o o o).weaken (by unfold tariff;omega) (Nat.zero_le _),
    fun he => Bool.noConfusion he,fun _ => hc.covers ?_⟩
  intro q hq
  exact (hy q).2 (by simpa using (show ¬(y q).1 = true from fun h => hn q ⟨hq,h⟩))

def scan (o : Fin m) (L : Library d m) (r : Rule) : Code (Slate d m) (Result m) :=
  .seq (.tab (Gate.check o L r)) (choose o r)

def scanW (m w : ℕ) := Fintype.card Gate * (Gate.fee m w + 2) + chooseW
def scanH (m h : ℕ) (P : Polynomial ℕ) := max (Gate.high m h P) (roof tariff 0)

theorem scan_ok (h₀ : Small g h z W) (hc : Control r W v p) (o : Fin m)
    (hl : Correct L w B₀) :
    Yields g (scan o L r) (slate z W v p) (Report r W (Covers r W v))
      (scanW m w) (scanH m h B₀) := by
  obtain ⟨y,hy,he⟩ := Yields.tab fun q => Gate.check_ok (q := q) (r := r) (v := v)
    (p := p) h₀ o hl
  exact Yields.seq hy (choose_ok hc o g y he)

end Weight

end Rank2.Prime
