import NR15.Frost.Package

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}
variable {T : ι → ℝ} {f₀ : ι → Mem Bool} {c₀ c₁ : Cache F} {t₀ : ℝ}
variable {u₀' u₁' : Dawn.Pack F} {p₀ p₁ : Pack F}
variable {a₁' a₂' : Bank.Input F} {y₀ y₁ : Dawn.Landing F}


theorem pay_one : Run.Bill F (RunOne (F:=F)) := by
  apply Run.Bill.uniform
  intro J a b t v
  choose p h e k l c w g using v
  have x := Paid.input (F:=F) (a:=a) (T:=t)
  have z := x.fst.snd
  have u : Paid F a (fun i => put (a i) (reset (a i).1.2)) t :=
    (x.fst.fst.pair (z.thenFixed fixed_reset g)).pair x.snd
  have m := u.seq (Bank.pay_job _ g c)
  have y := z.fst.fst.fst.fst.fst.fst
  have d := (y.pair z).seq (Journal.pay_levels _ g c)
  have r₀ : Paid F a (fun i => prepare (a i)) t :=
    ((((m.seq (Dawn.pay_lit k l)).pair m.snd).pair d).pair (z.thenFixed fixed_cache g))
  have r := r₀.seq (pay_done.paid h)
  have s := (r.fst.fst.fst.pair m.fst.snd.snd).seq (Dawn.unlit g w)
  have f : Paid F a (fun i => close (a i) (p i) |>.1) t :=
    (s.pair r.snd).thenFixed fixed_embed g
  let j := Fixed.var (F:=F) (X:=Dawn.Landing F)
  let o := Fixed.var (F:=F) (X:=Dawn.Landing F × ℕ)
  have q := (f.pair r.fst.snd).seq (j.fst.fst.fst.fst.fst.fst.fst.payTab (.num 0)
    (Run.smaller (o.fst.snd.get o.snd) (o.fst.fst.snd.get o.snd).snd.fst) _ g w)
  exact (f.pair q).congr fun i => (e i).symm


end NR15.Frost
