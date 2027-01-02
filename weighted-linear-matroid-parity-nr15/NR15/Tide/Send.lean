import NR15.Tide.Panel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tide

open NR53 NR53.Front NR15.Rake NR15.Loom Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem Bool} {K : ι → Mem Bool}
  {v : ℝ} {s : Cabinet F}

structure Costs (s : Packet F) (f : Mem Bool) (v : ℝ) : Prop where
  bound : Islet.Allowed s.1.1.1 f v
  depth : (s.2.1:ℝ) ≤ v
  work : (s.2.1:ℝ)*s.1.1.1.1.1 ≤ v

theorem pay_send {s : ι → Packet F} {gg : ι → MapData F} {t : ι → ℕ}
    (z : ∀ i, Costs (s i) (K i) (T i))
    (w : ∀ i, Quiet (s i).1.1.1 (K i) (gg i)) :
    Paid F (fun i => ((s i,gg i,t i),K i)) (fun i => send (s i) (gg i) (t i)) T := by
  let b := fun i => (s i,gg i,t i)
  have h : Budget T := fun i => (z i).bound.one
  have n := fun i => (z i).bound.total
  have u := Fixed.var (F := F) (X := Commit F)
  have y := Fixed.var (F := F) (X := Commit F × ℕ)
  have r := Fixed.var (F := F) (X := (Commit F × ℕ) × ℕ)
  have a := u.fst.fst.fst.fst
  have f := y.fst.fst.fst.fst.fst
  have g := y.fst.snd.fst
  have q := r.fst.fst.snd.fst
  have i := r.fst.snd
  have j := r.snd
  have pin := (wide_at_cost g y.snd).branch (mark_cost g y.snd) (f.snd.fst.get y.snd)
  have e := Fixed.by_test ((mark_cost q i).eq (mark_cost q j)) (.lit 0)
    (bend_cost r.fst.fst.fst.fst.fst.fst q i j)
  have k := a.fst.fst.payTab (.num 0) pin b h n
  have p := grid (s:=b) a e (fun i => (z i).bound) (fun i => (w i).output)
  have m₀ := Paid.input (F:=F) (T:=T) (a:=fun i => (b i, K i))
  have p₀ := (m₀.fst.seq ((a.fst.paid b h).pair k))
  have c := a.fst.fst.payTab (.lit 0) (ray_cost f g y.snd) b h n
  have m := a.fst.fst.payTab (.int 0)
    ((y.fst.fst.fst.fst.snd.get y.snd).plus
      (y.fst.snd.snd.scale (rate_cost g y.snd))) b h n
  have y' := p₀.fst.pair (p₀.snd.pair (p.pair (m₀.fst.seq c)))
  have r' := u.fst.fst.snd
  have d := (r'.fst.minus u.snd.snd.asInt).pair
    ((r'.snd.fst.dec u.snd.snd).pair r'.snd.snd)
  have next := (y'.pair (m₀.fst.seq m)).pair (m₀.fst.seq (d.paid b h))
  have rule := r.fst.fst.fst.snd.snd.get i
  have rows := u.fst.snd.fst.payRect a.fst.fst
    ((rule.get j).sub ((factor_cost q j).mul (rule.get (mark_cost q j)))) b h
    (fun j => ⟨(z j).depth,n j,(z j).work⟩)
  exact next.pair (m₀.fst.seq ((u.fst.snd.fst.paid b h).pair rows))

end NR15.Tide
