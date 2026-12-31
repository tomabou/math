import NR53.Raise
import NR53.Commit

/-! Width selection by actual trial runs on an ordinary signed
dictionary. All temporary prices are shifted before copying rows. -/
set_option autoImplicit false
namespace NR53.Forest
section
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
  {H : Type} [Fintype H] {D₀ : Skew.Family F (Fin n) (Ordinary.Name p S)}
  {R : Skew.Hubs D₀ H} {e : LocalAxes J S ≃ Fin m}
  {place : Ordinary.End p S → Fin n} {g : Fin n → Prop}
  {x : Front.PricedData F} {d : Mem ℕ}

def uplift (m : ℕ) (y : Plan) :=
  tab 0 m (fun i => y.1.1 - y.2.2.2.1 (y.2.1.2.1 i))

def feeds (r : Request) (y : Plan) (x : Front.PricedData F) (d : Mem ℕ) : Ordinary.Probe F :=
  (Ordinary.raised x r.1.1 r.2.2.2 d (uplift r.1.1 y),d,r.1.1)

def sendTrials (r : Request) (x : Front.PricedData F) (d : Mem ℕ) :=
  let y := plan r
  commit r y (Ordinary.reports (feeds r y x d))

namespace ForSet
variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include b v
local notation "X" => request m p a t w
local notation "Y" => plan X
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)

omit [DecidableEq F] [Fintype H] in
theorem adjust_price (i : Fin m) :
    (readTree m t).price i - (uplift m Y i.val:ℤ) =
      (Ordinary.shift (readTree m Y.2.2.2.2) Y.1.1).price i := by
  let f := testBounds m t Y.1.1 w
  have q : readTree m Y.2.2.2.2 = G.move D (fun k => f k.val) := b.motion f
  rw [q,uplift,tab_in _ _ i.isLt]
  have y : Y.2.1.2.1 i.val = (G.site i).val := (b.seat i).symm
  rw [y]
  have l : f (G.site i).val ≤ Y.1.1 := (b.capped v Y.1.1).valid _
  change (readTree m t).price i - ((Y.1.1-f (G.site i).val:ℕ):ℤ) =
    (readTree m t).price i + f (G.site i).val - Y.1.1
  omega

end ForSet

end

/-! Only scalar additions and comparisons, with the original unit
slots as indices. The area bound also covers the final price sums. -/
section
open Finset Phase Locations Graph Front Ordinary
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {m p n e M : I → ℕ} {t : I → TreeData}
  {w : I → Mem Bool} {a : I → Mem ℤ} {T : I → ℝ}
  {r : I → Request} {y : I → Plan} {x : I → PricedData F} {d f : I → Mem ℕ}

abbrev RaiseJob (F : Type) := PricedData F × ℕ × Mem Bool × Mem ℕ × Mem ℕ

theorem paid_raised (h : Budget T)
    (b : ∀ i, ((x i).1.1.1:ℝ)*((m i:ℝ)+1) ≤ T i) :
    Paid F (fun i => (x i,m i,w i,d i,f i))
      (fun i => raised (x i) (m i) (w i) (d i) (f i)) T := by
  let j := fun i => (x i,m i,w i,d i,f i)
  have u := Fixed.var (F := F) (X := RaiseJob F)
  have k := Fixed.var (F := F) (X := (RaiseJob F × ℕ) × ℕ)
  have e := k.fst.fst.snd.snd
  have a := (e.fst.get k.snd).both ((e.snd.fst.get k.snd).eq k.fst.snd)
  have q := u.fst.fst.fst.fst.tableSum u.snd.fst
    (a.branch (e.snd.snd.get k.snd) (.num 0)) j h b
  have r := Fixed.var (F := F) (X := PricedData F × Mem ℕ)
  have s := Fixed.var (F := F) (X := (PricedData F × Mem ℕ) × ℕ)
  have l (i) : ((x i).1.1.1:ℝ) ≤ T i :=
    (le_mul_of_one_le_right (by positivity) (by simp)).trans (b i)
  have t := (u.fst.paid j h).pair q
  have z := (s.fst.fst.snd.get s.snd).plus
    ((Fixed.num 2).scale (s.fst.snd.get s.snd).asInt)
  exact t.fst.fst.pair (t.seq (r.fst.fst.fst.fst.payTab (.int 0) z _ h l))

theorem paid_feeds (h : Budget T) (l : ∀ i, ((r i).1.1:ℝ) ≤ T i)
    (b : ∀ i, ((x i).1.1.1:ℝ)*(((r i).1.1:ℝ)+1) ≤ T i) :
    Paid F (fun i => ((r i,y i),x i,d i))
      (fun i => feeds (r i) (y i) (x i) (d i)) T := by
  let j := fun i => ((r i,y i),x i,d i)
  have u := Paid.input (F := F) (a := j) (T := T)
  have s := Fixed.var (F := F) (X := ((Request × Plan) × PricedData F × Mem ℕ) × ℕ)
  have y := s.fst.fst.snd
  have c := y.fst.fst.dec (y.snd.snd.snd.fst.get (y.snd.fst.snd.fst.get s.snd))
  have q := (Fixed.var (F := F) (X := (Request × Plan) × PricedData F × Mem ℕ)).fst.fst.fst.fst.payTab (.num 0) c j h l
  have z := u.fst.fst.fst.fst
  have a := u.snd.fst.pair (z.pair (u.fst.fst.snd.snd.snd.pair (u.snd.snd.pair q)))
  exact (a.seq (paid_raised h b)).pair (u.snd.snd.pair z)

end

end NR53.Forest
