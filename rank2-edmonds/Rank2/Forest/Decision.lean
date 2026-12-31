import Rank2.Forest.ComponentCode
import Rank2.Internal.Decision

/-!
# Decision-only pass over a supported scalar problem
A positive answer triggers a construction call. This separation is
only needed when passing the forest between different restrictions.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Component
open Internal Bundle Transfer Pencil Bridge Code Run Polynomial Circuit.Palette

variable {d m k t h c v w j u : ℕ} {K : Type} [Field K] [DecidableEq K] {B : Support m}
    {T : Tree B} {C : Mid m K} {b : Right m K} {σ : Fin k ↪ Fin m}
    {q : Internal.Decision.Solver d k} {P : ℕ[X]} {z : Fin d → K} {A D : Wire}
    {g : Gauge K} {x : A K} {a : Code A (Point d)}
    {L : Bank A Unit (Line k)} {R : Bank A (Line k) Unit}
    {M : Code A (Mat (Line k) (Line k))} {Q : D K → Prop}

def query (a : Code A (Point d)) (q : Internal.Decision.Solver d k) (p : Fin k → Fin k)
    (L : Bank A Unit (Line k)) (M : Code A (Mat (Line k) (Line k)))
    (R : Bank A (Line k) Unit) : Code A Flag :=
  .seq (.pair a (.pair (.tab fun i => .addr (p i))
    (.pair (.matrix L) (.pair M (.matrix R))))) q

def SafeFail (T : Tree B) (C : Mid m K) (b : Right m K) (e : Bool) :=
  (e = false ∧ ∀ t, Vanishes (T.predicted C b) C b B t) ∨
    (e = true ∧ ¬Vanishes (T.predicted C b) C b B 0)

omit [DecidableEq K] in
theorem reduce_vanishing (hc : Covers σ B) (hv : Vanishes (T.predicted C b) C b B 0) :
    Vanishes ((subTree T hc).predicted (subB σ C) (subR σ b))
      (subB σ C) (subR σ b) (Support.all k) 0 := by
  rw [←predicted]
  apply vanishes_of_test
  intro K' _ f y hy S hS
  have hr := insert_resolves (C.map f) σ hS
  have h := hv.test f _ (hc.on _) hr
  rw [inserted_product] at h
  exact h

theorem query_runs (hc : Covers σ B) (hq : Internal.Decision.Correct q t P)
    (ha : Meets (a.run (height g) x) z v h) (hz : Stage.Alphabet g c z)
    (hl : Delivers g L x (subL σ (T.predicted C b)) w h)
    (hm : Reads g M x (subB σ C) j h) (hb : Small g h (subB σ C))
    (hr : Delivers g R x (subR σ b) w h) (hs : Safe T C b) :
    ∃ e, Meets ((query a q (subTree T hc).parent L M R).run (height g) x) e
      (v+askW k w+j+t) (h+P.eval (c+h+d+k)) ∧ SafeFail T C b e := by
  obtain ⟨e,hf,hh⟩ := hq K g c h z (subTree T hc) _ _ _ hz hl.small hb hr.small
    (predicted T C b hc) ((safe T C b hc).mpr hs)
  have hp (i : Fin k) :
      Meets ((Code.addr ((subTree T hc).parent i)).run (height g) x)
        ((subTree T hc).parent i) 1 h := by simp [run,Meets,Run.step]
  have he := seq_meets (pair_meets ha (pair_meets (Code.tab_meets hp)
    (pair_meets hl.pack (pair_meets hm hr.pack)))) hf
  simp only [Line,Fintype.card_fin,Fintype.card_prod,Fintype.card_unit] at he
  refine ⟨e,he.weaken (by unfold askW; omega) (by omega),?_⟩
  cases e
  · exact .inl ⟨rfl,fun _ => vanished T C b hc (hh.mp rfl)⟩
  · exact .inr ⟨rfl,fun hv => (by decide : true ≠ false) (hh.mpr (reduce_vanishing hc hv))⟩

theorem decide_runs {f : Bool → Code A D} {b₀ : ℕ} (hc : Covers σ B)
    (hq : Internal.Decision.Correct q t P)
    (ha : Meets (a.run (height g) x) z v h) (hz : Stage.Alphabet g c z)
    (hl : Delivers g L x (subL σ (T.predicted C b)) w h)
    (hm : Reads g M x (subB σ C) j h) (hb : Small g h (subB σ C))
    (hr : Delivers g R x (subR σ b) w h) (hs : Safe T C b)
    (hk : ∀ e, SafeFail T C b e → Runs g (f e) x Q u b₀) :
    Runs g (.cond (query a q (subTree T hc).parent L M R) (f true) (f false)) x Q
      (v+askW k w+j+t+1+u) (max (h+P.eval (c+h+d+k)) b₀) := by
  obtain ⟨e,he,hq'⟩ := query_runs hc hq ha hz hl hm hb hr hs
  exact Runs.cond (f := f) he (hk e hq')

end Rank2.Forest.Component
