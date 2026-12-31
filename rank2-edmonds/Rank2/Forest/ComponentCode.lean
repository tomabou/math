import Rank2.Forest.Component

/-!
# Calling the connected solver and lifting its certificates

No full matrix is copied in this adapter. The only dense block requested
is the principal submatrix of the selected component.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Component
open Internal Bundle Transfer Pencil Bridge Code Run Polynomial

variable {d m k t h c v w j u : ℕ} {K : Type} [Field K] [DecidableEq K] {B : Support m}
    {T : Tree B} {C : Mid m K} {b : Right m K} {σ : Fin k ↪ Fin m}
    {q : Internal.Solver d k} {P : ℕ[X]} {z : Fin d → K} {A D : Wire}
    {g : Gauge K} {x : A K} {a : Code A (Point d)}
    {L : Bank A Unit (Line k)} {R : Bank A (Line k) Unit}
    {M : Code A (Mat (Line k) (Line k))} {Q : D K → Prop}

def ask (a : Code A (Point d)) (q : Internal.Solver d k) (p : Fin k → Fin k)
    (L : Bank A Unit (Line k)) (M : Code A (Mat (Line k) (Line k)))
    (R : Bank A (Line k) Unit) : Code A (Both Flag (Point k)) :=
  .seq (.pair a (.pair (.tab fun i => .addr (p i))
    (.pair (.matrix L) (.pair M (.matrix R))))) q

def askW (k w : ℕ) := k*3 + matCost 1 (k*2) w + matCost (k*2) 1 w

def Response (g : Gauge K) (T : Tree B) (C : Mid m K) (b : Right m K)
    (σ : Fin k → Fin m) (c : ℕ) (y : Both Flag (Point k) K) : Prop :=
  Stage.Bounded g (4*c+20) y.2 ∧
  ((y.1 = false ∧ ∀ t, Vanishes (T.predicted C b) C b B t) ∨
    (y.1 = true ∧ Answer T C b (Bundle.extend σ y.2)))

theorem ask_runs (hc : Covers σ B) (hq : Internal.Correct q t P)
    (ha : Meets (a.run (height g) x) z v h) (hz : Stage.Alphabet g c z)
    (hl : Delivers g L x (subL σ (T.predicted C b)) w h)
    (hm : Reads g M x (subB σ C) j h) (hb : Small g h (subB σ C))
    (hr : Delivers g R x (subR σ b) w h) (hs : Safe T C b) :
    Runs g (ask a q (subTree T hc).parent L M R) x (Response g T C b σ c)
      (v+askW k w+j+t) (h+P.eval (c+h+d+k)) := by
  obtain ⟨f,y,hf,hy,hh⟩ := hq K g c h z (subTree T hc) _ _ _ hz hl.small hb hr.small
    (predicted T C b hc) ((safe T C b hc).mpr hs)
  have hp (i : Fin k) :
      Meets ((Code.addr ((subTree T hc).parent i)).run (height g) x)
        ((subTree T hc).parent i) 1 h := by simp [run,Meets,Run.step]
  have he := seq_meets (pair_meets ha (pair_meets (Code.tab_meets hp)
    (pair_meets hl.pack (pair_meets hm hr.pack)))) hf
  simp only [Line,Fintype.card_fin,Fintype.card_prod,Fintype.card_unit] at he
  refine ⟨(f,y),he.weaken (by unfold askW; omega) (by omega),hy,?_⟩
  rcases hh with ⟨hf',hv⟩|⟨hf',ha'⟩
  · exact .inl ⟨hf',fun _ => vanished T C b hc hv⟩
  · exact .inr ⟨hf',answer T C b hc ha'⟩

abbrev Tail (A D : Wire) (k : ℕ) := Bool → Code (Both A (Both Flag (Point k))) D

def visit (a : Code A (Point d)) (q : Internal.Solver d k) (p : Fin k → Fin k)
    (L : Bank A Unit (Line k)) (M : Code A (Mat (Line k) (Line k)))
    (R : Bank A (Line k) Unit) (f : Tail A D k) : Code A D :=
  .keep (ask a q p L M R) (.cond (.seq .snd .fst) (f true) (f false))

theorem visit_runs {f : Tail A D k} {b₀ : ℕ} (hc : Covers σ B) (hq : Internal.Correct q t P)
    (ha : Meets (a.run (height g) x) z v h) (hz : Stage.Alphabet g c z)
    (hl : Delivers g L x (subL σ (T.predicted C b)) w h)
    (hm : Reads g M x (subB σ C) j h) (hb : Small g h (subB σ C))
    (hr : Delivers g R x (subR σ b) w h) (hs : Safe T C b)
    (hno : ∀ y : Fin k → K, (∀ t, Vanishes (T.predicted C b) C b B t) →
      Runs g (f false) (x,false,y) Q u b₀)
    (hyes : ∀ y : Fin k → K, Stage.Bounded g (4*c+20) y →
      Answer T C b (Bundle.extend σ y) → Runs g (f true) (x,true,y) Q u b₀) :
    Runs g (visit a q (subTree T hc).parent L M R f) x Q
      (v+askW k w+j+t+1+u) (max (h+P.eval (c+h+d+k)) b₀) := by
  unfold visit
  refine (Runs.bind (ask_runs hc hq ha hz hl hm hb hr hs) (v := 0+1+u)
    (b := max 0 b₀) ?_).weaken (by omega) (by omega)
  rintro ⟨e,y⟩ ⟨hy,h⟩
  have ht : Meets ((Code.seq (.snd (A := A) (B := Both Flag (Point k))) .fst).run (height g) (x,e,y))
      e 0 0 := by simp [run,Meets,Run.pure]
  refine Runs.cond (f := f) ht ?_
  rcases h with ⟨he,hv⟩|⟨he,hr⟩
  · change e = false at he
    subst e
    exact hno y hv
  · change e = true at he
    subst e
    exact hyes y hy hr

end Rank2.Forest.Component
