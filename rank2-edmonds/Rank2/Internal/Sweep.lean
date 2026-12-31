import Rank2.Internal.Choice

/-! Applying an accepted step to the full surface. Each cell can be
updated using one chart containing its two sites and the pivot site. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge.Scene
open Surface Transfer Pencil Frag
open Forest (Tree)

variable {m d h c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {M : Surface m K} {T : Tree (Support.all m)}
    {z : Fin d → K} {x : K} {r i j : Fin m} {v : Fin 3 → K}
    {A : Wire} {y : A K} {P : Code A (Scene d m)} {p : Fin m → Fin m}

def site (r : Fin m) : Ax m → Fin m
  | none => r
  | some i => i.1

def pos (s : Fin 3) : Ax m → Ax 3 := Option.map (fun q => (s,q.2))

omit [DecidableEq K] in
theorem cell_eq (M : Surface m K) (r : Fin m) (x : K) (u v : Ax m) :
    ((M.chart r (site r u) (site r v)).update 0 x) (pos 1 u) (pos 2 v) =
      M.update r x u v := by
  rw [chart_update]
  cases u <;> cases v <;> rfl

def siteCode (P : Code A (Scene d m)) : Ax m → SiteAddr A m
  | none => sites P 0
  | some i => .addr i.1

theorem site_ok (hp : Peek g P y (pack z p M r i j)) (u : Ax m) :
    Cost g (siteCode P u) y (site r u) 16 0 := by
  cases u with
  | none => exact (sites_ok hp 0).weaken (by decide) le_rfl
  | some i => exact (Cost.addr g y i.1).weaken (by decide) le_rfl

def shift3 : Code (Both Scalar (Face 3)) (Face 3) :=
  .matrix (Sheet.raised (Sheet.view .snd) 0 .fst)

theorem shift3_eq (L : Surface 3 K) (x : K) :
    val shift3 (x,L) = L.update 0 x := by
  rw [shift3,val_matrix]
  exact Sheet.ev_raised (Sheet.view (Code.snd : Code (Both Scalar (Face 3)) _)) .fst 0
    ((x,L) : Both Scalar (Face 3) K)

def updateCell (P : Code A (Scene d m)) (X : Code A Scalar) (u v : Ax m) : Code A Scalar :=
  let L := Read.chart (Read.dense (face P)) (layout P) (sites P 0)
    (siteCode P u) (siteCode P v)
  .get (.seq (.pair X L) shift3) (pos 1 u) (pos 2 v)

def updateAll (P : Code A (Scene d m)) (X : Code A Scalar) : Code A (Face m) :=
  .matrix (updateCell P X)

def unitW := Read.partW 42 + cap shift3 + 4
def updateH (h : ℕ) := max h (cap shift3*(h+1))
def updateW (m : ℕ) := Dense.area m unitW

theorem updateCell_ok (hp : Peek g P y (pack z p M r i j)) (hm : Small g h M)
    {X : Code A Scalar} (hx : Cost g X y x 0 h) (u v : Ax m) :
    Cost g (updateCell P X u v) y (M.update r x u v) unitW (updateH h) := by
  have hl := Read.chart_ok (Read.dense_ok (face_ok hp hm)) (layout_ok hp)
    ((sites_ok hp 0).weaken (by decide) le_rfl) (site_ok hp u) (site_ok hp v)
  have he := (hx.pair hl).fixed shift3
  rw [max_self,shift3_eq] at he
  rw [← cell_eq]
  exact he.cell _ _

theorem updateAll_ok (hp : Peek g P y (pack z p M r i j)) (hm : Small g h M)
    {X : Code A Scalar} (hx : Cost g X y x 0 h) :
    Cost g (updateAll P X) y (M.update r x) (updateW m) (updateH h) := by
  rw [updateW,← Dense.area_eq]
  exact Cost.matrix (updateCell_ok hp hm hx)

def rotating : Code (Both (Point 3) Scalar) (Point 3) := rotateF .fst .snd

theorem rotating_eq (v : Fin 3 → K) (x : K) : val rotating (v,x) = rotate v x :=
  rotateF_eq _ _ _

def sweep (m : ℕ) : Code (Bid d m) (Track d m) :=
  let P := (Code.fst.seq .fst : Code (Bid d m) (Scene d m))
  .pair (.pair (P.seq .fst) (.pair (updateAll P .snd)
    (.pair (sites P 1) (.pair (sites P 2) (sites P 0)))))
    (.seq (.pair (.seq .fst .snd) .snd) rotating)

def sweepW (m : ℕ) := updateW m + cap rotating
def sweepH (h : ℕ) := max (updateH h) (cap rotating*(h+1))

theorem sweep_ok (hz : Stage.Alphabet g c z) (hc : c+2 ≤ h)
    (hm : Small g h M) (hb : Stage.Bounded g h v)
    (hx : height g x ≤ c) (T : Tree (Support.all m)) (r i j : Fin m) :
    Cost g (sweep m) ((pack z T.parent M r i j,v),x)
      (pack z T.parent (M.update r x) i j r,rotate v x) (sweepW m) (sweepH h) := by
  let Y := pack z T.parent M r i j
  have hp := Peek.fst (A := Track d m) (B := Scalar) g (Y,v) x
  have ht := hp.right.cost (h := h) hb
  have he := (Peek.snd (A := Track d m) (B := Scalar) g (Y,v) x).cost
    (h := h) (hx.trans (by omega))
  have hl := hp.left.left.cost (config_low hz T.parent)
  have hs := (sites_ok hp.left 1).pair ((sites_ok hp.left 2).pair (sites_ok hp.left 0))
  have hu := updateAll_ok hp.left hm he
  have hv := (ht.pair he).fixed rotating
  rw [max_self,rotating_eq] at hv
  have hr := hl.pair (hu.pair hs)
  exact (hr.pair hv).weaken (W := sweepW m) (H := sweepH h) (by unfold sweepW; omega) (by unfold sweepH updateH; omega)

end Rank2.Internal.Bridge.Scene
