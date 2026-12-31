import Rank2.Internal.Walk

/-! Preparation of all edge ratios and the proposed shifted chart
using only a constant number of entries per vertex. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Surface Transfer Pencil Frag
open Forest (Tree)

abbrev Scene (d m : ℕ) := Both (Config d m) (Both (Face m) (Slots m))
abbrev Plan (d m : ℕ) := Both (Scene d m) Scalar

namespace Scene
variable {m d h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A : Wire} {g : Gauge K} {M : Surface m K}
    {p : Fin m → Fin m} {z : Fin d → K} {x : K} {r i j : Fin m}
    {u : A K} {P : Code A (Scene d m)}

def pack (z : Fin d → K) (p : Fin m → Fin m) (M : Surface m K) (r i j : Fin m) :
    Scene d m K := (config z p,M,r,i,j)

def same (m : ℕ) : Code (Both (SiteIndex m) (SiteIndex m)) Flag :=
  both (.le (.toNat .fst) (.toNat .snd)) (.le (.toNat .snd) (.toNat .fst))

theorem same_eq (i j : Fin m) :
    val (same m) (K := K) (i,j) = decide (i=j) := by
  apply Bool.eq_iff_iff.mpr
  rw [same,val_both,val_le,val_le]
  simp only [val_toNat,val_fst,val_snd,decide_eq_true_eq]
  exact ⟨fun h => Fin.ext (le_antisymm (of_decide_eq_true h.1) (of_decide_eq_true h.2)),
    fun h => by subst j; exact ⟨decide_eq_true le_rfl,decide_eq_true le_rfl⟩⟩

def parents (P : Code A (Scene d m)) := ((P.seq .fst).seq .snd).seq .fst
def layout (P : Code A (Scene d m)) := ((P.seq .fst).seq .snd).seq .snd
def face (P : Code A (Scene d m)) := (P.seq .snd).seq .fst
def slots (P : Code A (Scene d m)) := (P.seq .snd).seq .snd
def sites (P : Code A (Scene d m)) : Fin 3 → SiteAddr A m :=
  ![(slots P).seq .fst,((slots P).seq .snd).seq .fst,((slots P).seq .snd).seq .snd]

theorem parents_ok (hp : Peek g P u (pack z p M r i j)) :
    Cost g (parents P) u p 0 0 := hp.left.right.left.cost (fun _ => trivial)

theorem layout_ok (hp : Peek g P u (pack z p M r i j)) :
    Cost g (layout P) u vector 0 0 := hp.left.right.right.cost (fun _ _ => trivial)

theorem face_ok (hp : Peek g P u (pack z p M r i j)) (hm : Small g h M) :
    Cost g (face P) u M 0 h := hp.right.left.cost hm

theorem sites_ok (hp : Peek g P u (pack z p M r i j)) (s : Fin 3) :
    Cost g (sites P s) u (Bundle.triple r i j s) 0 0 := by
  fin_cases s
  · exact hp.right.right.left.cost trivial
  · exact hp.right.right.right.left.cost trivial
  · exact hp.right.right.right.right.cost trivial

def chart (P : Code A (Scene d m)) : Code A (Face 3) :=
  Read.part (Read.dense (face P)) (layout P) (sites P)

theorem chart_ok (hp : Peek g P u (pack z p M r i j)) (hm : Small g h M) :
    Cost g (chart P) u (M.chart r i j) (Read.partW 42) h :=
  Read.part_ok (Read.dense_ok (face_ok hp hm)) (layout_ok hp)
    (fun l => (sites_ok hp l).weaken (by decide) le_rfl)

def edge (P : Code A (Scene d m)) (l : Fin m) : Code A (Face 3) :=
  Read.chart (Read.dense (face P)) (layout P)
    (sites P 0) ((parents P).atIdx l) (.addr l)

theorem edge_ok (hp : Peek g P u (pack z p M r i j)) (hm : Small g h M) (l : Fin m) :
    Cost g (edge P l) u (M.chart r (p l) l) (Read.partW 42) h :=
  Read.chart_ok (Read.dense_ok (face_ok hp hm)) (layout_ok hp)
    ((sites_ok hp 0).weaken (by decide) le_rfl)
    (((parents_ok hp).get l).weaken (by decide) le_rfl)
    ((Cost.addr g u l).weaken (by decide) le_rfl)

def measureOne (l : Fin m) : Code (Plan d m) Rate :=
  .seq (.pair (.seq (.pair ((parents .fst).atIdx l) (.addr l)) (same m))
    (.pair .snd (edge .fst l))) Rate.compute

def measure (m : ℕ) : Code (Plan d m) (Rates m) := .tab measureOne

def oneW := 15 + Read.partW 42 + cap Rate.compute
def oneH (h : ℕ) := max (max 12 h) (cap Rate.compute * (max 12 h+1))

theorem measure_one_ok (z : Fin d → K) (p : Fin m → Fin m) (hm : Small g h M)
    (r i j : Fin m) (hx : height g x ≤ h) (l : Fin m) :
    Cost g (measureOne (d := d) l) (pack z p M r i j,x)
      (Rate.gather p M r x l) oneW (oneH h) := by
  have hp := Peek.fst (A := Scene d m) (B := Scalar) g (pack z p M r i j) x
  have ht := Cost.snd (A := Scene d m) (B := Scalar) (g := g) (h := h)
    (y := x) (pack z p M r i j) hx
  have hv := (parents_ok hp).get l
  have hu := Cost.addr (A := Plan d m) g (pack z p M r i j,x) l
  have hs := (hv.pair hu).fixed (same m)
  rw [same_eq] at hs
  have hs' : Cost g (.seq (.pair ((parents .fst).atIdx l) (.addr l)) (same m) :
      Code (Plan d m) Flag) (pack z p M r i j,x) (decide (p l = l)) 15 12 := hs
  have he := hs'.pair (ht.pair (edge_ok hp hm l))
  rw [max_self] at he
  exact he.fixed Rate.compute

theorem measure_ok (z : Fin d → K) (p : Fin m → Fin m) (hm : Small g h M)
    (r i j : Fin m) (hx : height g x ≤ h) :
    Cost g (measure m) (pack z p M r i j,x) (Rate.gather p M r x)
      (m*(oneW+2)) (oneH h) := by
  simpa only [measure,Fintype.card_fin] using Cost.table (measure_one_ok z p hm r i j hx)

end Scene
end Rank2.Internal.Bridge
