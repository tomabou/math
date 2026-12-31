import Rank2.Forest.GridReport

/-! Conversion after a fast working-field run. On return no field
values have to descend through the extension simulator. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Pencil Transfer Internal Large Large.Scheme Run Code Primal

variable {K : Type} [Field K] [DecidableEq K] {m n p N w H G b R t C L B k D E : ℕ}
    {x : Fin m → K} {g : Gauge K} {a : Data n p m K} {α : K}
    {y : Report n p m} {full : Bool}

def reopen (n p m : ℕ) : Code (Both (Session n p m) (Point m)) (Session n p m) :=
  .pair (.pair (.seq .fst (.seq .fst .fst))
    (.seq (.pair (.seq .fst (.seq .fst (.seq .snd .fst))) .snd) (activate m)))
    (.seq .fst .snd)

theorem reopen_ok (g : Gauge K) (a : Data n p m K) (α : K) (s : Support m) (x z : Fin m → K) :
    Meets ((reopen n p m).run (height g) (((a,s,x),α),z)) ((a,actual z,z),α) (m*7) 0 := by
  let e : Both (Session n p m) (Point m) K := (((a,s,x),α),z)
  have ha : Meets ((.seq .fst (.seq .fst .fst) : Code (Both (Session n p m) (Point m)) _).run
      (height g) e) a 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht : Meets ((.pair (.seq .fst (.seq .fst (.seq .snd .fst))) .snd :
      Code (Both (Session n p m) (Point m)) (Named m)).run (height g) e) (s,z) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have he : Meets ((.seq .fst .snd : Code (Both (Session n p m) (Point m)) _).run
      (height g) e) α 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact (pair_meets (pair_meets ha (seq_meets ht (activate_ok (g := g) s z))) he).weaken
    (by omega) le_rfl

def begin (q : Scheme N w H G) (n p m : ℕ) : Code (Session n p m) (Frame m m) :=
  let y := (.seq .fst (.seq .snd .snd) : Code (Session n p m) (Point m))
  .pair (.pair (.seq .fst (initial q n p m)) (.pair y .snd)) y

def convert (q : Scheme N w H G) (u : Scheme R t C L) (s : Scheme B k D E) (n p m : ℕ) :
    Code (Session n p m) (Response n p m) :=
  ((begin q n p m).seq (sweep u s m)).keep ((reopen n p m).seq (report q n p m))

def conversionH (N H G R C L B D E b : ℕ) :=
  let h := initialH N H G b
  h + panelH R C L B D E h + reportH N H G b

def conversionW (m w t k : ℕ) := 36*w+sweepW m t k

theorem convert_ok (q : Scheme N w H G) (u : Scheme R t C L) (s : Scheme B k D E)
    (hi : Fintype.card (Fin n) ≤ N) (hj : Fintype.card (Fin p) ≤ N)
    (hk : Fintype.card (Line m) ≤ N) (hm : Fintype.card (Line m) ≤ R)
    (hd : 2*side m ≤ B) (ha : InputBound g b a)
    (hx : Stage.Bounded g b x) (hb : 2 ≤ b) (hc : height g α ≤ b)
    (h₀ : Third α) (hy : Realization full a y x) :
    ∃ Y, Meets ((convert q u s n p m).run (height g) ((a,y.2.1,x),α))
      Y (conversionW m w t k) (conversionH N H G R C L B D E b) ∧ Valid full a α Y := by
  obtain ⟨r,P,he,hP,hp⟩ := initial_ok q hi hj hk ha hx y.2.1
  let A : Session n p m K := ((a,y.2.1,x),α)
  let e := (.seq .fst (.seq .snd .snd) : Code (Session n p m) (Point m))
  have hf : Meets ((.fst : Code (Session n p m) _).run (height g) A) (a,y.2.1,x) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have he' : Meets (e.run (height g) A) x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hh : Meets ((.pair e .snd : Code (Session n p m) _).run (height g) A)
      (x,α) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hv := pair_meets (pair_meets (seq_meets hf he) hh) he'
  have hi' : b ≤ initialH N H G b :=
    (show b ≤ formH N H b by unfold formH;omega).trans (roof_mono _ _ _ _ (show 0 ≤ 7 by decide))
  obtain ⟨z,hs,_,hr,hpr,ho⟩ := sweep_ok u s hm hd hP h₀ (hb.trans hi')
    (hc.trans hi') (hx.mono hi')
  obtain ⟨Y,hw,hY⟩ := report_ok q hi hj hk ha (fun i => allowed_height hb hc (ho i))
    hc h₀ (selected hy hp hr hpr.zero) ho
  refine ⟨Y,(keep_meets (seq_meets hv hs)
    (seq_meets (reopen_ok g a α y.2.1 x z) hw)).weaken ?_ ?_,hY⟩
  · have := q.area
    have hn := Nat.le_mul_of_pos_left N q.pos
    simp at hk
    unfold conversionW;omega
  · unfold conversionH;dsimp only;omega

end Rank2.Triple
