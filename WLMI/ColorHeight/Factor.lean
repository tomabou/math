import WLMI.ColorHeight.Rules

/-! # Products and reciprocals with a bounded controlling operand -/
noncomputable section
namespace WLMI.ColorHeight
open History Twin WeightBits BodyHeight Design
variable {N k b : ℕ} {X Y Z : Ty}

structure Multiplier (p : Expr X .real) : Prop where
  checked : Certified p
  result : ∀ ⦃N k : ℕ⦄ (h : 0 < N) (ι : Design.Name → Fin k) (x : V),
    RealHeight (out (raw h ι p) x).weight (budget N)

theorem integral {r : ℝ} (h : RealAt 1 b r) : RealHeight r b := by
  obtain ⟨q,rfl,hq⟩ := h
  exact ⟨q,rfl,hq.height (by decide) (Nat.two_pow_pos _)⟩

theorem Multiplier.zero : Multiplier (.atom (X:=X) .origin) :=
  ⟨.atom trivial,fun _ _ _ _ _ => integral (RealAt.zero ..)⟩

theorem Multiplier.one : Multiplier (.atom (X:=X) .unit) :=
  ⟨.atom trivial,fun _ _ _ _ _ => integral (RealAt.one (Nat.two_pow_pos _))⟩

variable {p q : Expr X .real}

theorem Multiplier.pull {a : Expr Y X} (hp : Multiplier p) (ha : Certified a) :
    Multiplier (a.seq p) := by
  refine ⟨ha.seq hp.checked,?_⟩
  intro N k h ι x
  rw [raw_seq,out_seq]
  exact hp.result h ι _

theorem Multiplier.ite {c : Expr X .bit} (hc : Certified c)
    (hp : Multiplier p) (hq : Multiplier q) : Multiplier (.ite c p q) := by
  refine ⟨hc.ite hp.checked hq.checked,?_⟩
  intro N k h ι x
  rw [raw_ite,out_branch]
  split
  · exact hp.result h ι _
  · exact hq.result h ι _

theorem out_op (h : 0 < N) (ι : Design.Name → Fin k) (x : V)
    (a : Expr X Y) (o : Op Y Z) :
    out (raw h ι (.seq a (.atom o))) x =
      (instruction (o.scalar (K:=ℚ) (N:=N))).apply (out (raw h ι a) x) := by
  rw [raw_seq,raw_atom,out_seq,out_seq,out_atom,out_atom,out_pair]
  rfl

theorem Certified.operation {a : Expr X Y} {o : Op Y Z} (ha : Certified a)
    (ho : ∀ ⦃N k : ℕ⦄ (h : 0 < N) (ι : Design.Name → Fin k) (x : V),
      RealGuard (budget N) (instruction (o.scalar (K:=ℚ) (N:=N))) (out (raw h ι a) x)) :
    Certified (.seq a (.atom o)) := by
  intro N k h ι
  rw [raw_seq,raw_atom]
  have hs := Safe.pair (a:=.atom .fst) (by color_plain) (ha h ι)
  have g := hs.seq (c:=.atom .snd) (by color_plain)
  change Safe _ (.seq _ (.seq (.atom .snd) (.atom _)))
  intro x
  have hg := g.step (o:=instruction (o.scalar (K:=ℚ) (N:=N))) (by
    intro y
    rw [out_seq,out_atom,out_pair]
    exact ho h ι y)
  intro e he
  change e ∈ ev (.seq _ (.seq (.atom .snd) (.atom _))) x at he
  apply hg x e
  change e ∈ ev _ _
  rw [ev_seq,ev_seq] at he
  rw [ev_seq,ev_seq,out_seq,List.append_assoc]
  exact he

theorem Multiplier.inv (hp : Multiplier p) : Multiplier (.seq p (.atom .recip)) := by
  refine ⟨hp.checked.operation ?_,?_⟩
  · intro N k h ι x _
    exact hp.result h ι x
  · intro N k h ι x
    rw [out_op]
    exact (hp.result h ι x).inv

theorem Certified.mul (hp : Certified p) (hq : Multiplier q) :
    Certified (.seq (.pair p q) (.atom .times)) := by
  apply (hp.pair hq.checked).operation
  intro N k h ι x _
  rw [raw_pair,out_pair]
  exact Or.inr (hq.result h ι x)

end WLMI.ColorHeight
