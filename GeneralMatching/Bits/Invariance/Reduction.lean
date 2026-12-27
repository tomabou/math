import GeneralMatching.Bits.Invariance.Double

/-! 二つの正規化と復元をつなぎ、同一の算術記録を得る。 -/
namespace GM.Reduction
open WM.Machine Double
noncomputable section
variable {σ A : Type} {f : Core σ A}

theorem optimizer_trace (p : Cmd ℝ f) {G : Graph} {c : Objective} {a : A}
    {s : Work σ} (t : Work σ) (same : EqualAt p (H G c s).input a s.2 t.2)
    (ht : p.trace ((H G c s).input,a) s.2 = p.trace ((H G c s).input,a) t.2)
    (sub : (p.run ((H G c s).input,a) s.2).val.1 ⊆ (H G c s).edges) :
    (optimizer p).trace (c,G.input,a) s = (optimizer p).trace (c,G.input,a) t := by
  rw [Cmd.value] at sub
  change (f ((prepare (c,G.edges) s.1).1,a) s.2).1 ⊆ (coreGraph G c s.1).edges at sub
  have rt := recover_trace t.1 sub
  have inp := (prepared_eq c G.edges s.1 t.1).1
  have pt := prepare_trace c G.edges s.1 t.1
  change EqualAt p (prepare (c,G.edges) s.1).1 a s.2 t.2 at same
  change p.trace ((prepare (c,G.edges) s.1).1,a) s.2 =
    p.trace ((prepare (c,G.edges) s.1).1,a) t.2 at ht
  have v := same.1
  rw [Cmd.value,Cmd.value] at v
  simp only [optimizer,Cmd.trace_bind,Cmd.trace_seq,Cmd.trace_left,Cmd.trace_right,
    Cmd.trace_pure,Graph.input,←inp,←v,pt,rt,ht]

theorem program_trace (p : Cmd ℝ f) {G : Graph} {a b : A} {s : Store σ} (t : Store σ)
    (same₁ : EqualAt p (H G (cardBonus G.edges) s.1).input a s.1.2 t.1.2)
    (same₂ : EqualAt p (H G ordinary s.2).input b s.2.2 t.2.2)
    (trace₁ : p.trace ((H G (cardBonus G.edges) s.1).input,a) s.1.2 =
      p.trace ((H G (cardBonus G.edges) s.1).input,a) t.1.2)
    (trace₂ : p.trace ((H G ordinary s.2).input,b) s.2.2 =
      p.trace ((H G ordinary s.2).input,b) t.2.2)
    (left : goodAt p G a s.1 (cardBonus G.edges)) (right : goodAt p G b s.2 ordinary) :
    (program p).trace (G.input,a,b) s = (program p).trace (G.input,a,b) t := by
  have l := (optimizer_eq p (G:=G) (c:=cardBonus G.edges) (a:=a)
    (s:=s.1) t.1 same₁ left.1.sub).1
  have r := (optimizer_eq p (G:=G) (c:=ordinary) (a:=b)
    (s:=s.2) t.2 same₂ right.1.sub).1
  have lt := optimizer_trace p (G:=G) (c:=cardBonus G.edges) (a:=a)
    (s:=s.1) t.1 same₁ trace₁ left.1.sub
  have rt := optimizer_trace p (G:=G) (c:=ordinary) (a:=b)
    (s:=s.2) t.2 same₂ trace₂ right.1.sub
  simp only [Graph.input,cardBonus,ordinary] at l r lt rt
  simp only [program,Cmd.trace_bind,Cmd.trace_onInput,Cmd.trace_left,Cmd.trace_right,
    Cmd.trace_pure,Graph.input,l,r,lt,rt]

end
end GM.Reduction

