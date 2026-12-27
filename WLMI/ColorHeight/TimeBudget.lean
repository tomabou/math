import WLMI.ColorHeight.TimeSelect

/-! # Price growth charged just for the operations that can affect an output -/
noncomputable section
namespace WLMI.ThreadBits.Digits.RealTime
open Model LV Height Height.Flow BodyHeight
open Twin (Link tree)
open WeightBits (Ext)
variable {K X Y Z : Type} [Field K] [DecidableEq K]
    {k q w a b c : ℕ} {C : Machine K}
    {I : Link X X} {J : Link Y Y} {H : Link Z Z}
    {A : Inv q X} {B : Inv q Y} {F : Inv q Z} {p : Jet K X Y} {r : Jet K Y Z}
set_option maxHeartbeats 500000

def Keep (C : Machine K) (k q w : ℕ) (I : Link X X)
    (A : Inv q X) (B : Inv q Y) (p : Jet K X Y) (b : ℕ) :=
  ∀ (s : WeightBits.State q) (x : X) (u : p.Space), A s x → Good C k I p x u →
    ∃ t : WeightBits.State q, Ext s (w*b) t ∧ B t (out p x u)

namespace Keep

theorem ticks (D : Ledger C k q w) (hp : Twin.Joint C.link I J p p) (ht : JetTicks p b) :
    Keep C k q w I (fun s x => RealLeaves s.den s.bound (I.repr x))
      (fun s y => RealLeaves s.den s.bound (J.repr y)) p b := by
  intro s x u hx ok
  obtain ⟨t,he,hy⟩ := JetBound.checked (s:=s) D hp _ _ hx ok
  exact ⟨t,he.more (Nat.mul_le_mul_left _ (ht _)),hy⟩

theorem link (L : Laws C) (P : Pull C) (hp : Twin.Joint C.link I J p p)
    (fp : Keep C k q w I A B p a) (fr : Keep C k q w J B F r b) :
    Keep C k q w I A F (p.link r) (a+b) := by
  rintro s x ⟨u,v⟩ hx ok
  obtain ⟨ha,hb⟩ := JetBound.split L P hp x u v ok
  obtain ⟨t,ht,hy⟩ := fp s x u hx ha
  obtain ⟨z,hz,hv⟩ := fr t _ v hy hb
  erw [Flow.link,Nat.mul_add]
  exact ⟨z,ht.trans hz,hv⟩

theorem iterate (L : Laws C) (P : Pull C) (E : PullFalse C)
    {p : Jet K X X} (hp : Twin.Joint C.link I I p p)
    {f : X → Bool} (c : Build K f a)
    (hc : Twin.Program C.link I Twin.same c.program c.program)
    (fp : Keep C k q w I A A p b) (m : ℕ) :
    Keep C k q w I A A (Jet.iterate c p m) (b*m) := by
  induction m with
  | zero =>
    intro s x u h _
    change ∃ t, Ext s _ t ∧ A t (out (Jet.plain (Build.atom (K:=K) .copy)) x u)
    erw [Flow.plain]
    exact ⟨s,(Ext.refl _).more (Nat.zero_le _),h⟩
  | succ m ih =>
    intro s x u h ok
    let d := p.link (Jet.iterate c p m)
    let e := Jet.plain (Build.atom (K:=K) (X:=X) .copy)
    change ∃ t, Ext s _ t ∧ A t (out (Jet.branch c e d) x u)
    erw [Flow.branch]
    split
    · erw [Flow.plain]
      exact ⟨s,(Ext.refl _).more (Nat.zero_le _),h⟩
    · rename_i he
      have ho := E.branch P c hc e d x u.1 u.2 ok (Bool.eq_false_iff.mpr he)
      rw [Nat.mul_succ,Nat.add_comm]
      exact link L P hp fp ih s x u.2 h ho

end Keep
end WLMI.ThreadBits.Digits.RealTime
