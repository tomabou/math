import Rank2.Internal.Roll

/-! Starting at the origin and a regular witness. The origin is loaded
directly. The only general inverse in alignment is at the witness. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge.Storage
open Surface Transfer Pencil Polynomial
open Forest (Tree)

abbrev Lead (d m : ℕ) := Both (Input d m) (Point m)

variable {m d k : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {h c j N w H l t u G U : ℕ} {z : Fin d → K}
    {a : Left m K} {B S W : Mid m K} {b : Right m K} {v : Fin m → K}
    {T : Tree (Support.all m)}
    {F : Book.Rebuild m k} {q : Avoid d m} {P : ℕ[X]}
    {f : Dense.Product m} {e : Dense.Inverter m}

def origin (m : ℕ) : Code (Lead d m) (Point m) := .tab fun _ => .lit false

def start (k : ℕ) (f : Dense.Product m) (e : Dense.Inverter m) :
    Code (Lead d m) (Storage d m k) :=
  let I := ((Code.fst.seq .snd).seq .snd : Code (Lead d m) (Instance m))
  .pair (.pair (.seq .fst .fst) (.pair (.seq (.seq .fst .snd) .fst) (Read.layout m)))
    (.pair
      (.pair (origin m) (Book.startup k (I.seq (Dense.load m))))
      (.pair .snd (Book.startup k (.seq (.pair I .snd) (Dense.loaded f e)))))

def starting (k : ℕ) (a : Left m K) (B : Mid m K) (b : Right m K) (v : Fin m → K) :
    Twin m k K :=
  ⟨0,v,Book.blank (initial a B b) k,Book.blank (point a B (res B (scales v)) b) k⟩

def startW (m k t u : ℕ) := m*8+(m*3+(Dense.area m 4+k*(Book.zeroW m+2)) +
  (Dense.pointW m t u+k*(Book.zeroW m+2)))

def stateH (N G U h : ℕ) := max (2*h+3) (Dense.pointH N G U h)

theorem origin_ok (g : Gauge K) (x : Lead d m K) :
    Cost g (origin m) x (0 : Fin m → K) (m*3) 2 := by
  have hh := Cost.table (p := fun _ : Fin m => (Code.lit false : Code (Lead d m) _))
    (v := (0 : Fin m → K)) (fun _ => Cost.lit g x false)
  rw [Fintype.card_fin] at hh
  exact hh

variable (hf : MM.Valid f t G) (he : Elim.Gauss e u (4*N) U)
    (hi : m*2+1 ≤ N)
    (ha : Small g h a) (hB : Small g h B) (hb : Small g h b)
    (hc : c+2 ≤ h) (hv : Stage.Bounded g h v)

include hf he hi ha hB hb hc in
theorem limit : Limit g c h (stateH N G U h) a B b := by
  refine ⟨hc,le_max_left _ _,?_⟩
  intro y S hy hs
  have hm := Dense.small_point hf he (by rw [Read.ax_card]; exact hi) ha hB hb hy (by omega) hs
  exact fun i j => (hm i j).trans (le_max_right _ _)

include hf he hi ha hB hb hc hv in
theorem start_ok (hz : Stage.Alphabet g c z) (T : Tree (Support.all m))
    (hw : Witness a B b v) (k : ℕ) :
    Cost g (start (d := d) k f e) ((z,T.parent,a,B,b),v)
      ((starting k a B b v).pack z T.parent) (startW m k t u) (stateH N G U h) := by
  let X : Lead d m K := ((z,T.parent,a,B,b),v)
  have hp := Peek.fst (A := Input d m) (B := Point m) g X.1 X.2
  have hv' := (Peek.snd (A := Input d m) (B := Point m) g X.1 X.2).cost (h := h) hv
  have hz' := hp.left.cost (h := c) hz.2
  have hp' := hp.right.left.cost (h := 0) (fun _ => trivial)
  have hI := hp.right.right.cost (h := h) ⟨ha,hB,hb⟩
  have hx := hz'.pair (hp'.pair (Read.layout_cost (A := Lead d m) g X m))
  have hu := hI.seq (Dense.load_ok ha hB hb (by omega))
  have hr := (hI.pair hv').seq (Dense.loaded_ok hf he (by rw [Read.ax_card]; exact hi)
    ha hB hb hv (by omega) (of_regular hw.1))
  have hy := (origin_ok (d := d) (m := m) g X).pair (Book.startup_ok hu k)
  have hy' := hv'.pair (Book.startup_ok hr k)
  exact (hx.pair (hy.pair hy')).weaken (by unfold startW; omega) (by unfold stateH; omega)

omit [DecidableEq K] in
include hv in
theorem initial_holds (hl : Limit g c h j a B b) (hs : Safe T B b)
    (heq : a = T.predicted B b) (hw : Witness a B b v) (k : ℕ) :
    (starting k a B b v).Holds g c h j T a B b 0 (res B (scales v)) := by
  have hr := of_regular hw.1
  have hu : Stage.Bounded g (c+2) (0 : Fin m → K) := fun _ =>
    (Fits.zero (b := 0) (d := 1) g one_ne_zero (ValidScale.one _)).height_le.trans (by omega)
  have hd : Duel T a B b 0 v 0 := by
    subst a
    exact Duel.start hs hw (fun _ hi => by cases hi)
  have hh : 2 ≤ j := by have := hl.diff; omega
  have hm : Small g j (initial a B b) := by
    rw [initial,← point_zero]
    exact hl.point (fun i => (hu i).trans hl.coords) hd.regular
  refine ⟨hl,hd,hr,?_,Book.blank_flat _ _,hu,hv,
    (Book.low_blank hm hh k).mono (le_max_left _ _),
    (Book.low_blank (hl.point hv hr) hh k).mono (le_max_left _ _)⟩
  rw [point_zero]; exact Book.blank_flat _ _

def run (F : Book.Rebuild m k) (q : Avoid d m) (hk : 0 < k)
    (f : Dense.Product m) (e : Dense.Inverter m) (r₀ : Fin m) : Code (Lead d m) (Clue d m) :=
  .seq (start k f e) (align F q hk r₀)

def runW (m k l w t u : ℕ) := startW m k t u + costW m k l w

def runH (P : ℕ[X]) (m k c h N H G U : ℕ) :=
  let j := stateH N G U h
  max j (turnH P m k c j N H)

include hf he hi ha hB hb hc hv in
theorem run_ok (hz : Stage.Alphabet g c z) (hs : Safe T B b)
    (heq : a = T.predicted B b) (hw : Witness a B b v)
    (hF : MM.Valid F w H) (hq : Fast.Avoids q l P)
    (hk : k*2 ≤ N) (hk' : 0 < k) (r₀ : Fin m) :
    Reports g c z T B b (run F q hk' f e r₀) ((z,T.parent,a,B,b),v)
      (runW m k l w t u) (runH P m k c h N H G U) := by
  have hl := limit hf he hi ha hB hb hc
  have hy := initial_holds hv hl hs heq hw k
  have hv' (i : Fin k) : (starting k a B b v).Vacant i :=
    ⟨Book.blank_empty _ _,Book.blank_empty _ _⟩
  exact Reports.bind (start_ok hf he hi ha hB hb hc hv hz T hw k)
    (align_ok hz hF hi hk hq hk' r₀ hy hv')

end Rank2.Internal.Bridge.Storage
