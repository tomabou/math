import WLMI.BodyHeight.Lengths

/-! # The reciprocal of the actual sampled radius -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits Model Model.Build
variable {w : Fin n → ℚ} {u d m : ℕ} {x y : V} {L : List Event}
  {K : Type} [Field K] [DecidableEq K]

def plusCell (m : ℕ) : Twin.Tree :=
  .seq (.pair (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))) (.atom (.read m)))
    (.seq (.atom .snd) (.atom .snd))) (.atom .add)

def loadStep (x : V) (i : Fin m) (y : V) :=
  observe (plusCell m) (.prod x (.prod (.nat i.val) y))

theorem load_tree (m : ℕ) :
    tree (Ball.loadCode (K:=K) (n:=m)).program = .fold m (.atom .zero) (plusCell m) := by rfl

theorem load_pass (h : Lengths w u L m x) (g : Additive w u L y) (j : ℕ) (hj : j ≤ m) :
    let z := Journal.countdown (loadStep x) j hj y
    Additive w u (L ++ z.events) z.erase.eval.1 := by
  induction j generalizing L y with
  | zero =>
    change Additive w u (L ++ []) y
    rwa [List.append_nil]
  | succ j ih =>
    let v := Value.prod x (.prod (.nat j) y)
    let t := plusCell m
    have ha : Additive w u (L ++ ev t v) (out t v) := by
      apply Additive.add
      · exact h ⟨j,hj⟩
      · exact g
    dsimp only
    rw [Journal.countdown,ev_delay,out_delay,events_bind,result_bind,← List.append_assoc]
    exact ih (h.extend _) ha (Nat.le_of_succ_le hj)

theorem loaded (h : Lengths w u L m x) :
    Made w u 1 L (tree (Ball.loadCode (K:=K) (n:=m)).program) x := by
  rw [load_tree]
  constructor
  · intro k hk hs
    apply Tame.after _ hs
    apply Tame.of_atoms
    repeat' first | constructor | exact fun _ _ => trivial
  · have ha := load_pass (h.extend (ev (.atom .zero) x)) Additive.zero m le_rfl
    unfold ev out
    rw [observe,out_delay,ev_delay,Journal.fold,events_bind,result_bind,←List.append_assoc]
    exact ha.args

theorem observed_radius (b : ℕ) (h : Lengths w u L m x) :
    Made w u 4 L (tree (Ball.radiusCode (K:=K) (n:=m) b).program) x := by
  have g := ((((count_factor (K:=K) (X:=Wt m) (w:=w) (u:=u) 96).pair
    (count_factor (K:=K) (X:=Wt m) b)).step .rtimes).step .rinv)
  exact (((loaded (K:=K) h).mono (by decide : 1 ≤ 3)).pair (g.after _ x)).step .rtimes

theorem rate (b J : ℕ) (h : Lengths w u L m x) :
    Made w u 6 L (tree (Ball.rateCode (K:=K) (n:=m) b J).program) x := by
  have g := (((count_factor (K:=K) (X:=Wt m) (w:=w) (u:=u) 4).pair
    (count_factor (K:=K) (X:=Wt m) J)).step .rtimes).mono (by decide : 2 ≤ 5)
  exact ((g.after L x).pair ((observed_radius (K:=K) b (h.extend _)).step .rinv)).step .rtimes

end WLMI.BodyHeight
