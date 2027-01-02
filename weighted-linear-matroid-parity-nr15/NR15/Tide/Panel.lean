import NR15.Islet.Paid
import NR15.Loom.Tick
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tide

open NR53 NR53.Front NR15.Rake NR15.Loom Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem Bool} {K : ι → Mem Bool}
  {v : ℝ} {s : Cabinet F}


def page (x : Front.Data F) (f : Mem Bool) := Islet.compress x f

def clear (x : Front.Data F) (f : Mem Bool) := rare (page x f) x.2.2.1

theorem limit (p : Islet.Allowed x f v) : Limit (page x f) v :=
  ⟨p.width,fun i q => (p.named q).1,(Nat.cast_le.mpr p.fee).trans p.due⟩

theorem grid {s : ι → X} {d : X → Front.Data F} {g : (X × ℕ) × ℕ → F}
    (p : Fixed F d) (u : Fixed F g) (w : ∀ i, Islet.Allowed (d (s i)) (K i) (T i))
    (a : ∀ i, rare (page (d (s i)) (K i)) (fun j k => g ((s i,j),k))) :
    Paid F (fun i => (s i, K i)) (fun i => rectangle (d (s i)).1.2 (d (s i)).1.1
      (fun j k => g ((s i,j),k))) T := by
  have b : Budget T := fun i => (w i).one
  have r := Paid.input (F:=F) (a:=fun i => (s i,K i)) (T:=T)
  have e := ((r.fst.seq (p.paid _ b)).pair r.snd).seq (Islet.pay_compress w)
  have t := Fixed.var (F:=F) (X:=((X × Front.Data F) × ℕ) × ℕ)
  have z := ((t.fst.fst.fst.pair t.fst.snd).pair t.snd).seq u
  exact (r.fst.pair e).seq (pay_grid Fixed.right z (fun i => limit (w i)) a)

structure Safe (x : Front.Data F) (f : Mem Bool) : Prop where
  shape : Islet.Shape x f
  sparse : clear x f

structure Quiet (x : Front.Data F) (f : Mem Bool) (z : MapData F) : Prop where
  output : rare (page x f) (turned x z)
  reverse : ∀ i < x.1.1, ∀ j < x.1.2, (page x f).2.1 i = (page x f).2.1 j →
    markAt z i = markAt z j ∨ bend x z i j = 0

structure Valid (s : Cabinet F) (f : Mem Bool) : Prop where
  safe : Safe s.1.1.1.1 f
  closed : Islet.Closed (litData (armed s)) f
  silent : Quiet s.1.1.1.1 f (rootMap (armed s))


end NR15.Tide
