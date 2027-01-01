import FastLDMI.Ibis.Signal

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Ibis
open Global.Finder Arms Polar Reef Crag
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}


/-- The mathematical content needed from the expanded instance after
the supports have been projected to the original arms. -/
structure Rules (S : Slots U) (B : Matrix U U K) (f : U → K) (q : U → ℤ)
    (h k p : U) (L : Ledger U V K) (pick : Ink U V K → Finset U) : Prop where
  useful : Useful (fun _ => True) act L.entries
  hue : ∀ e ∈ L.entries, ∃ t, Fen.colored q t e.vec ∧ ∀ i, e.name = some i → q i = t
  silent : ∀ x, Hush (act x) L.entries → ∀ d, S.Allowed d → ¬S.Success B f d x
  win : ∀ x e, First (act x) e L.entries → S.Allowed (pick e) ∧ S.Success B f (pick e) x ∧
    ∀ d, S.Allowed d → S.Beyond (pick e) d → S.Success B f d x → d = pick e
  named : ∀ i, occurs L.entries i → S.hub i = h ∧ i ≠ h ∧ i ≠ k ∧ i ≠ p
  order : ∀ P e R, L.entries = P ++ e :: R → ∀ i, e.name = some i →
    ∀ j, occurs R j → S.height j < S.height i
  pass : ∀ P e R, L.entries = P ++ e :: R → ∀ i, e.name = some i →
    ∀ x, Hush (act x) P → ∀ j, S.hub j = h →
    S.height i < S.height j ∨ (j = i ∧ act x e = 0) → Drift.quiet S B f j x
  ordinary : ∀ e ∈ L.entries, ∀ i, e.name = some i →
    ∀ x, act x e = x i + Jet.value L.rods (L.cash x) i
  hides : ∀ i, occurs L.entries i → ∀ e ∈ special L.entries, e.vec i = 0
  free : ∀ i, occurs L.entries i → ∀ j, L.roots j i = 0
  line : ∀ u J, Barrier L.entries u J → Jet.Line S q u J L.rods

variable {g₀ : Rules S B f q h k p L pick}

theorem act_add (x y : U → K) (e : Ink U V K) :
    act (x+y) e = act x e + act y e := add_dotProduct _ _ _

theorem act_smul (c : K) (x : U → K) (e : Ink U V K) :
    act (c • x) e = c • act x e := smul_dotProduct _ _ _

namespace Rules
include g₀

theorem proper (m : e ∈ L.entries) : S.Allowed (pick e) ∧ pick e ≠ ∅ := by
  classical
  obtain ⟨x,_,y⟩ := g₀.useful.first m
  obtain ⟨a₀,b,_⟩ := g₀.win _ _ y
  exact ⟨a₀,nonempty b⟩

theorem orth : Hush (act f) L.entries := by
  by_contra b
  obtain ⟨e,y⟩ := First.exists b
  exact source_off _ (g₀.win _ _ y).2.1

include w

theorem leading (u : L.entries = P ++ e :: R) (v : Hush (act y) P) :
    S.Success B f (pick e) y ↔ act y e ≠ 0 := by
  refine ⟨fun z y₀ => ?_,fun r => (g₀.win _ _ ⟨P,R,u,v,r⟩).2.1⟩
  obtain ⟨x,_,b,g⟩ := g₀.useful _ _ _ u
  obtain ⟨a₀,c,_⟩ := g₀.win _ _ ⟨P,R,u,b,g⟩
  obtain ⟨r,n⟩ := cancel (w:=w) a₀ c z
  apply n
  apply (g₀.win _ e _).2.1
  refine ⟨P,R,u,fun i m => ?_,?_⟩
  · rw [act_add,act_smul,b i m,v i m,smul_zero,add_zero]
  rw [act_add,act_smul,y₀,smul_zero,add_zero]
  exact g

theorem strict (u : L.entries = P ++ e :: R) (v : Hush (act y) P)
    (m : S.Allowed d) (n : S.Beyond (pick e) d) (s : S.Success B f d y) :
    d = pick e := by
  by_cases a₀ : act y e ≠ 0
  · exact (g₀.win _ _ ⟨P,R,u,v,a₀⟩).2.2 d m n s
  push Not at a₀
  obtain ⟨x,_,b,g⟩ := g₀.useful _ _ _ u
  by_cases z : S.Success B f d x
  · exact (g₀.win _ _ ⟨P,R,u,b,g⟩).2.2 d m n z
  have y₀ : First (act (x+y)) e L.entries := by
    refine ⟨P,R,u,fun i w => ?_,?_⟩
    · rw [act_add,b i w,v i w,add_zero]
    rw [act_add,a₀,add_zero];exact g
  exact (g₀.win _ _ y₀).2.2 d m n (successful_add (w:=w) m z s)

end Rules

end
end FastLDMI.Ibis
