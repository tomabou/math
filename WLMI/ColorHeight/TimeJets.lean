import WLMI.ColorHeight.TimeBase
import WLMI.Delay.SpineCycle

/-! # Uniform upper clocks on every possible tape of a randomized routine -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open Model LV
variable {K X Y Z : Type} [Field K] [DecidableEq K] {a b c t h l n N : ℕ}

def JetTicks (p : Jet K X Y) (b : ℕ) := Ticks p.body b

namespace JetTicks

theorem more {p : Jet K X Y} (hp : JetTicks p a) (h : a ≤ b) : JetTicks p b :=
  Ticks.more hp h

theorem link {p : Jet K X Y} {q : Jet K Y Z} (hp : JetTicks p a) (hq : JetTicks q b) :
    JetTicks (p.link q) (a+b+7) := by
  rintro ⟨x,u,v⟩
  change ((p.link q).run x (u,v)).2 ≤ _
  rw [Jet.link_run]
  simp only [addCost]
  have ha : (p.run x u).2 ≤ a := hp _
  have hb : (q.run (p.run x u).1 v).2 ≤ b := hq _
  omega

theorem input {p : Jet K Y Z} {f : X → Y} (A : Build K f a) (hp : JetTicks p b) :
    JetTicks (p.input A) (a+b+3) := by
  rintro ⟨x,u⟩
  change ((p.input A).run x u).2 ≤ _
  rw [Jet.input_run A p x u]
  simp only [addCost]
  have ha := (A.spec x).2
  have hb : (p.run (f x) u).2 ≤ b := hp _
  omega

theorem carry {p : Jet K X Y} (hp : JetTicks p a) : JetTicks p.carry (a+2) := by
  rintro ⟨x,u⟩
  change (p.carry.run x u).2 ≤ _
  rw [Jet.carry_run p x u]
  have ha : (p.run x u).2 ≤ a := hp _
  omega

theorem post {p : Jet K X Y} {f : Y → Z} (B : Build K f b) (hp : JetTicks p a) :
    JetTicks (p.applyB B) (a+b) := Ticks.seq hp (Ticks.build B)

theorem plain {f : X → Y} (A : Build K f a) : JetTicks (Jet.plain A) (2+a) :=
  Ticks.seq Ticks.atom (Ticks.build A)

theorem toss {f : Bits N l × X → Y} (A : Build K f a) :
    JetTicks (Jet.toss A) (2+2+1+a) :=
  Ticks.seq (Ticks.pair Ticks.atom Ticks.atom) (Ticks.build A)

theorem branch {f : X → Bool} (A : Build K f a) {p q : Jet K X Y}
    (hp : JetTicks p b) (hq : JetTicks q c) : JetTicks (Jet.branch A p q)
      (2+a+1+((2+(2+2)+1+b)+(2+(2+2)+1+c))) :=
  Ticks.branch (Ticks.seq Ticks.atom (Ticks.build A))
    (Ticks.seq (Ticks.pair (a:=2) (b:=4) Ticks.atom (Ticks.seq Ticks.atom Ticks.atom)) hp)
    (Ticks.seq (Ticks.pair (a:=2) (b:=4) Ticks.atom (Ticks.seq Ticks.atom Ticks.atom)) hq)

theorem iterate {f : X → Bool} (A : Build K f a) {p : Jet K X X}
    (hp : JetTicks p b) (n : ℕ) : JetTicks (Jet.iterate A p n) (4+n*(a+b+40)) := by
  induction n with
  | zero =>
    change JetTicks (Jet.plain (Build.atom (.copy (X:=X)) (K:=K))) _
    exact (plain _).more (by simp)
  | succ n ih =>
    change JetTicks (Jet.branch A (Jet.plain (Build.atom .copy)) (p.link (Jet.iterate A p n))) _
    apply (branch A (plain (Build.atom .copy)) (link hp ih)).more
    simp only [Nat.succ_mul]
    omega

end JetTicks
end WLMI.ThreadBits.Digits
