import Rank2.Internal.Scene

/-! Three-slot portraits with a freshly predicted row. The row is
always computed from the tree of the full problem. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge.Scene
open Surface Transfer Pencil Frag
open Forest (Tree)

abbrev Tone := Both (Point 3) (Both Scalar (Face 3))
abbrev Combined (d m : ℕ) := Both (Plan d m) (Rates m)
abbrev Portrait := Both Flag (Face 3)

variable {m d h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {M : Surface m K}
    {T : Tree (Support.all m)} {z : Fin d → K} {x : K} {r i j : Fin m}

def picture (T : Tree (Support.all m)) (M : Surface m K) (r i j : Fin m) : Surface 3 K :=
  (shape 0 (T.predicted M.mid M.rhs) M.mid M.rhs).chart r i j

def weights (T : Tree (Support.all m)) (M : Surface m K) (r i j : Fin m) : Fin 3 → K :=
  fun s => T.weight M.mid M.rhs (Bundle.triple r i j s)

def tint : Code Tone (Face 3) :=
  let e := Sheet.raised (Sheet.view (Code.snd.seq .snd : Code Tone (Face 3))) 0 (.seq .snd .fst)
  .matrix fun u v => match u, v with
    | none,none => .lit false
    | none,some (s,p) => .mul (.atIdx .fst s) (if p = 0 then
        .sub (.lit false) (e (vector s 1) none) else e (vector s 0) none)
    | some a,b => e (.some a) b

theorem tint_ok (T : Tree (Support.all m)) (M : Surface m K) (r i j : Fin m) (x : K) :
    val tint (weights T (M.update r x) r i j,x,M.chart r i j) =
      picture T (M.update r x) r i j := by
  let Y : Tone K := (weights T (M.update r x) r i j,x,M.chart r i j)
  let e := Sheet.raised (Sheet.view (Code.snd.seq .snd : Code Tone (Face 3))) 0 (.seq .snd .fst)
  have hh (a b : Ax 3) : val (e a b) Y = (M.update r x).chart r i j a b := by
    rw [← ev_apply]
    have he : ev e Y = (M.update r x).chart r i j := by
      rw [show e = _ from rfl, Sheet.ev_raised]
      exact chart_update M r i j x
    rw [he]
  funext a b
  rw [tint,val_matrix]
  rcases a with _|a
  · rcases b with _|⟨s,p⟩
    · rfl
    · change val (.mul (.atIdx .fst s) (if p = 0 then
        .sub (.lit false) (e (vector s 1) none) else e (vector s 0) none)) Y = _
      by_cases hp : p = 0
      · rw [ite_eq_left hp,val_mul,val_sub,val_false,zero_sub,hh]
        subst p; rfl
      · rw [ite_eq_right hp,val_mul,hh]
        fin_cases p
        · exact False.elim (hp rfl)
        · rfl
  · cases b <;> exact hh (.some a) _

def paths (m : ℕ) : Code (Combined d m) (Point 3) :=
  let P := (Code.fst.seq .fst : Code (Combined d m) (Scene d m))
  .tab fun s => .seq (.pair (parents P) (.pair .snd (sites P s))) (Rate.walk m m)

def allPass (m : ℕ) : Code (Combined d m) Flag :=
  every fun l : Fin m => .seq (.atIdx .snd l) .fst

def render (m : ℕ) : Code (Combined d m) Portrait :=
  .pair (allPass m) (.seq (.pair (paths m)
    (.pair (.seq .fst .snd) (chart (.seq .fst .fst)))) tint)

def portrait (m : ℕ) : Code (Plan d m) Portrait :=
  .keep (measure m) (render m)

def combine (z : Fin d → K) (T : Tree (Support.all m)) (M : Surface m K)
    (r i j : Fin m) (x : K) : Combined d m K :=
  ((pack z T.parent M r i j,x),Rate.gather T.parent M r x)

def pathW (m : ℕ) := 3*(Rate.walkW m+2)
def pathH (m h : ℕ) := max h (Rate.walkH m h)

theorem paths_ok (z : Fin d → K) (i j : Fin m)
    (hv : Low g h (Rates m) (Rate.gather T.parent M r x)) :
    Cost g (paths m) (combine z T M r i j x) (weights T (M.update r x) r i j)
      (pathW m) (pathH m h) := by
  let X := combine z T M r i j x
  have hp := (Peek.fst (A := Plan d m) (B := Rates m) g X.1 X.2).left
  have hs := (Peek.snd (A := Plan d m) (B := Rates m) g X.1 X.2).cost hv
  have hc := parents_ok hp
  unfold paths pathW
  rw [show 3*(Rate.walkW m+2) = Fintype.card (Fin 3)*(Rate.walkW m+2) by simp]
  apply Cost.table
  intro s
  have he := (hc.pair (hs.pair (sites_ok hp s))).seq
    (Rate.weight_ok hv (Bundle.triple r i j s))
  exact he.weaken (by omega) (by unfold pathH; omega)

theorem allPass_ok (z : Fin d → K) (i j : Fin m)
    (hv : Low g h (Rates m) (Rate.gather T.parent M r x)) :
    ∃ f, Cost g (allPass m) (combine z T M r i j x) f (m*4+1) h ∧
      (f = true ↔ regular M.mid (scales (spike r x)) ∧
        Safe T (M.update r x).mid (M.update r x).rhs) := by
  let X := combine z T M r i j x
  have hs := (Peek.snd (A := Plan d m) (B := Rates m) g X.1 X.2).cost hv
  have he := Cost.every (p := fun l : Fin m =>
    Code.seq (.atIdx (.snd : Code (Combined d m) (Rates m)) l) .fst)
    (a := fun l => (Rate.gather T.parent M r x l).1) (fun l => (hs.get l).left)
  rw [Fintype.card_fin] at he
  obtain ⟨f,hf,hh⟩ := he
  exact ⟨f,hf,hh.trans (Rate.safe_iff T M r x)⟩

def renderW (m : ℕ) := (m*4+1)+(pathW m+Read.partW 42+cap tint)
def renderH (m h : ℕ) :=
  let u := max (pathH m (oneH h)) h
  max u (cap tint*(u+1))
def portraitW (m : ℕ) := m*(oneW+2)+renderW m

theorem render_ok (z : Fin d → K) (i j : Fin m)
    (hm : Small g h M) (hx : height g x ≤ h)
    (hv : Low g (oneH h) (Rates m) (Rate.gather T.parent M r x)) :
    ∃ f, Cost g (render m) (combine z T M r i j x)
      (f,picture T (M.update r x) r i j) (renderW m) (renderH m h) ∧
      (f = true ↔ regular M.mid (scales (spike r x)) ∧
        Safe T (M.update r x).mid (M.update r x).rhs) := by
  let Y := combine z T M r i j x
  have hp := Peek.fst (A := Plan d m) (B := Rates m) g Y.1 Y.2
  have hq := hp.right.cost (h := h) hx
  have ht := chart_ok hp.left hm
  have hh := ((paths_ok z i j hv).pair (hq.pair ht)).fixed tint
  rw [show Y.1.2 = x from rfl,tint_ok,max_self] at hh
  obtain ⟨f,hf,he⟩ := allPass_ok z i j hv
  refine ⟨f,(hf.pair hh).weaken (by unfold renderW; omega) ?_,he⟩
  apply max_le _ le_rfl
  exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

theorem portrait_ok (z : Fin d → K) (T : Tree (Support.all m)) (r i j : Fin m)
    (hm : Small g h M) (hx : height g x ≤ h) :
    ∃ f, Cost g (portrait m) (pack z T.parent M r i j,x)
      (f,picture T (M.update r x) r i j) (portraitW m) (renderH m h) ∧
      (f = true ↔ regular M.mid (scales (spike r x)) ∧
        Safe T (M.update r x).mid (M.update r x).rhs) := by
  have hv := measure_ok z T.parent hm r i j hx
  obtain ⟨f,hf,he⟩ := render_ok (T := T) z i j hm hx hv.low
  exact ⟨f,(hv.keep hf).weaken le_rfl (max_le
    (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))) le_rfl),he⟩

end Rank2.Internal.Bridge.Scene
