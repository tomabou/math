import FastLDMI.Blocking.AdvanceCost
import FastLDMI.MM.Run

/-! End-of-group materialisation. Padding to `m+n+1+k²` permits a
single narrow product for every pending rank, even for empty axes.
The sum of the padding is bounded by the number of used positions. -/

namespace FastLDMI.Blocking.Root
open MM

def cap (m n k : ℕ) := m+n+1+k^2

def Thin (g : Seed) : Prop :=
  ∀ {K : Type} [Field K] {m n k : ℕ} (x : Mat K m k) (y : Mat K k n),
    (g.run (cap m n k) x y).value = product x y

variable {K : Type} [Field K] [DecidableEq K] {m n k : ℕ} {s : Shape n} {g : Seed}

namespace Buffer
open Term

def start : Term K (Mat K m n) (Buffer K m n 0) :=
  arg.pair ((tab <| tab zero).pair (tab <| tab zero))

theorem start_val (a : Mat K m n) : start.val a = nil a := rfl

theorem start_work : (start (K := K) (m := m) (n := n)).work = 13 + m*7 := by
  simp only [work,start,arg,tab,pair,zero,Atom.work,Code.work,loopCost]
  ring

def flush (g : Seed) (b : Buffer K m n k) : Result (Buffer K m n 0) :=
  let p := g.run (cap m n k) b.2.1 b.2.2
  let z := (subtract.pipe start).run (b.1,p.value)
  ⟨z.value,3+4+2+1+p.cost+3+z.cost+1⟩

theorem flush_val (h : Thin g) (b : Buffer K m n k) :
    value (flush g b).value = value b := by
  simp only [flush,Term.run_eq,pipe,start_val,h b.2.1 b.2.2,nil_value]
  rfl

def fee (g : Seed) (K : Type) [Field K] (m n k : ℕ) :=
  g.work K (cap m n k) m n k + 250*(m+n+1)^2

theorem flush_le (g : Seed) (b : Buffer K m n k) :
    (flush g b).cost + 20 ≤ fee g K m n k := by
  have eq : (subtract.pipe (start (K := K) (m := m) (n := n))).work =
      (subtract (K := K) (m := m) (n := n)).work + (start (K := K) (m := m) (n := n)).work + 1 :=
    rfl
  simp only [flush,Term.run_eq,Seed.run_eq,fee,eq,start_work,subtract_work]
  nlinarith

end Buffer

namespace Deck

def flush (g : Seed) :
    {n : ℕ} → {s : Shape n} → Deck K k s → Result (Deck K 0 s)
  | _,_,.base a => ⟨.base a,1+1+2⟩
  | _,_,.step d b t a =>
    let z := flush g d
    let y := Buffer.flush g b
    ⟨.step z.value y.value t a,1+4+z.cost+1+y.cost+1+5⟩

def bill (g : Seed) (K : Type) [Field K] (k : ℕ) : {n : ℕ} → Shape n → ℕ
  | _,.base _ => 4
  | _,@Shape.step m s n => bill g K k s + Buffer.fee g K m n k

theorem flush_le (g : Seed) (d : Deck K k s) :
    (flush g d).cost ≤ bill g K k s := by
  induction d with
  | base => exact le_rfl
  | step d b t a ih =>
    simp only [flush,bill]
    have := Buffer.flush_le g b
    omega

theorem flush_web (h : Thin g) (d : Deck K k s) : (flush g d).value.web = d.web := by
  induction d with
  | base => rfl
  | step d b t a ih => simp only [flush,web,ih,Buffer.flush_val h]

theorem flush_reach (h : Thin g) (d : Deck K k s) :
    (flush g d).value.reach = d.reach := by rw [reach_eq,flush_web h,← reach_eq]

theorem flush_valid (h : Thin g) {d : Deck K k s} (v : d.Valid) : (flush g d).value.Valid := by
  induction d with
  | base => exact trivial
  | step d b t a ih =>
    simp only [flush,Valid,flush_reach h,Buffer.flush_val h]
    exact ⟨ih v.1,v.2⟩

theorem flush_sound (h : Thin g) {d : Deck K k s} {c : s.Labels} (v : d.Sound c) :
    (flush g d).value.Sound c := by
  induction d with
  | base => exact trivial
  | step d b t a ih =>
    simp only [flush,Sound,flush_reach h]
    exact ⟨ih v.1,v.2⟩

theorem flush_reserve (g : Seed) (d : Deck K k s) :
    (flush g d).value.reserve = d.reserve := by
  induction d with
  | base => rfl
  | step d b t a ih => simp only [flush,reserve,ih]

end Deck
end FastLDMI.Blocking.Root
