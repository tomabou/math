import NR15.Scan.Hits

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scan

open NR53 NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X Y : Type}
  {T : ι → ℝ} {i j k l n m h b p q : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {u v : Mem ℕ} {r : Mem Bool} {s : Ids}
variable {σ : Mem ℕ} {b₀ : Info} {a₀ : ℕ × ℕ × F}

abbrev Report (F : Type) := Order F × Info

theorem pay_post (z : ι → Report F) (b : Budget T) (l : ∀ i, ((z i).1.2.1:ℝ) ≤ T i) :
    Paid F z (fun i => record (z i).1.1 (z i).1.2 (z i).2) T := by
  have k := Fixed.var (F:=F) (X:=Report F)
  have v := k.fst.fst
  have a := Fixed.var (F:=F) (X:=(Report F × ℕ) × Mem ℕ)
  have x := a.fst.fst.fst.fst
  have p := a.fst.snd
  have w := (fix_keep x.snd.fst.fst x.fst p).branch (fix_link x a.fst.fst.snd p) (.num 0)
  have e := pay_run k.fst.snd v.snd.fst.snd.snd.fst (a.snd.put p w) b l
  have h := Fixed.var (F:=F) (X:=Report F × Mem ℕ)
  have y := h.fst.fst.fst
  have d := y.snd.fst.snd.snd.fst
  have t := y.snd.snd.snd
  have f := (fix_exists y h.fst.snd).branch
    (d.put (y.snd.fst.fst.snd.fst.get t) (h.fst.snd.fst.inc (.num 1))) d
  have r := (Paid.input.pair e).thenFixed
    (Fixed.by_test (t.lt y.snd.fst.fst.fst.snd) h.snd f) b
  have j := Fixed.var (F:=F) (X:=(Report F × ℕ) × Mem (Card F))
  have g := j.fst.fst.fst.fst
  have q := j.fst.snd
  have m := (fix_keep g.snd.fst.fst g.fst q).branch (fix_paint g j.fst.fst.snd q)
    (zero_cost (.num 0))
  have u := pay_run k.fst.snd v.snd.fst.snd.snd.snd (j.snd.put q m) b l
  exact ((fix_book v).paid _ b).pair (r.pair u)

theorem paid_record (z : ι → Order F) (b : Budget T) (l : ∀ i, ((z i).2.1:ℝ) ≤ T i) :
    Paid F z (fun i => record (z i).1 (z i).2 (sparse (z i).2 (unpack (z i).1))) T :=
  (Paid.input.pair (pay_hits _ b l)).seq (pay_post _ b l)


end NR15.Scan
