import Rank2.Internal.Twin

/-! Machine operations on the pair of centers. Refreshing is optional
and preserves the represented values exactly. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge.Storage
open Surface Transfer Pencil
open Forest (Tree)

variable {m d k : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {h c j N w H : ℕ} {z : Fin d → K}
    {a : Left m K} {B S W : Mid m K} {b : Right m K}
    {T : Tree (Support.all m)} {Y : Twin m k K} {r : Fin m} {t : K}
    {A : Wire} {x : A K} {P : Code A (Storage d m k)} {F : Book.Rebuild m k}

def view (P : Code A (Storage d m k)) : View A m :=
  let L := P.seq .fst
  let D := (P.seq .snd).seq .fst
  let E := (P.seq .snd).seq .snd
  ⟨(L.seq .snd).seq .snd,(L.seq .snd).seq .fst,Book.read (D.seq .snd),
    Book.read (E.seq .snd),D.seq .fst,E.seq .fst⟩

def refresh (F : Book.Rebuild m k) : Code (Storage d m k) (Storage d m k) :=
  let D := (Code.snd.seq .fst : Code (Storage d m k) (Side m k))
  let E := (Code.snd.seq .snd : Code (Storage d m k) (Side m k))
  .pair .fst (.pair
    (.pair (D.seq .fst) ((D.seq .snd).seq (Book.rebuild F)))
    (.pair (E.seq .fst) ((E.seq .snd).seq (Book.rebuild F))))

def single (i : Fin k) (r : Fin m) : Code (Both (Side m k) Scalar) (Side m k) :=
  .pair (.write (.seq .fst .fst) (.addr r) .snd)
    (.keep (.sub .snd (.atIdx (.seq .fst .fst) r))
      (Book.append (.seq (.seq .fst .fst) .snd) i r .snd))

def push (i : Fin k) (r : Fin m) : Code (Both (Storage d m k) Scalar) (Storage d m k) :=
  let P := (Code.fst : Code (Both (Storage d m k) Scalar) (Storage d m k))
  .pair (P.seq .fst) (.pair
    (.seq (.pair ((P.seq .snd).seq .fst) .snd) (single i r))
    (.seq (.pair ((P.seq .snd).seq .snd) .snd) (single i r)))

def readH (k j : ℕ) := Book.readH k (Book.factorH j)
def pushW (m k : ℕ) := 2*(2+(3+Book.appendW m k))
def pushH (k j : ℕ) := Book.appendH k (Book.factorH j)
def refreshW (m k w : ℕ) := 2*Book.rebuildW m k w
def refreshH (N H j : ℕ) := Book.denseH N H (Book.factorH j)

theorem single_ok {D : Book m k K} {u : Fin m → K}
    (hu : Stage.Bounded g (Book.factorH j) u) (hd : Low g (Book.factorH j) (Ledger m k) D.pack)
    (ht : height g t ≤ Book.factorH j) (he : height g (t-u r) ≤ j) (i : Fin k) :
    Cost g (single i r) ((u,D.pack),t)
      (Function.update u r t,(D.record i r (t-u r)).pack)
      (2+(3+Book.appendW m k)) (pushH k j) := by
  let L := ((u,D.pack),t)
  have hp := Peek.fst (A := Side m k) (B := Scalar) g (u,D.pack) t
  have ha := hp.left.cost (h := Book.factorH j) hu
  have ht' := Cost.snd (A := Side m k) (B := Scalar) (g := g) (h := Book.factorH j)
    (y := t) (u,D.pack) ht
  have hx := ht'.sub (ha.get r)
  have hv := Peek.fst (A := Both (Side m k) Scalar) (B := Scalar) g L (t-u r)
  have hw := hv.left.right.cost hd
  have hz := Cost.snd (A := Both (Side m k) Scalar) (B := Scalar) (g := g) (h := Book.factorH j)
    (y := t-u r) L (he.trans (le_max_left _ _))
  have hq := (ha.write ht' r).pair (hx.keep (Book.append_ok hw hz i r))
  have hl : Book.factorH j ≤ pushH k j := Book.appendH_ge _ _
  apply hq.weaken le_rfl
  apply max_le (max_le hl hl)
  apply max_le _ le_rfl
  unfold Book.appendH Book.readH
  apply le_trans _ (le_max_left _ _)
  have hh : Book.factorH j ≤ Book.factorH j + Book.factorH j + 3 + 3 := by omega
  have e : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hw := Nat.le_mul_of_pos_left (Book.factorH j + Book.factorH j + 3 + 3)
    (by omega : 0 < k * 2)
  omega

variable (hy : Y.Holds g c h j T a B b S W)

omit [DecidableEq K] in
include hy in
theorem coord_low :
    Stage.Bounded g (Book.factorH j) Y.u ∧ Stage.Bounded g (Book.factorH j) Y.v := by
  obtain ⟨e,f,_,q⟩ := hy.sizes
  exact ⟨fun l => (hy.lowU l).trans (e.trans (f.trans q)),fun l => (hy.lowV l).trans (f.trans q)⟩

include hy in
theorem ready (hp : Peek g P x (Y.pack z T.parent)) :
    (view P).Ready g x T.parent Y.D.flat Y.E.flat Y.u Y.v (Book.readW k) (readH k j) := by
  have hs := Book.readH_ge k (Book.factorH j)
  obtain ⟨hl,hr⟩ := coord_low hy
  exact ⟨hp.left.right.right.cost (fun _ _ => trivial),
    hp.left.right.left.cost (fun _ => trivial),
    Book.read_ok (hp.right.left.right.cost hy.lowD),
    Book.read_ok (hp.right.right.right.cost hy.lowE),
    hp.right.left.left.cost (fun i => (hl i).trans hs),
    hp.right.right.left.cost (fun i => (hr i).trans hs)⟩

include hy in
theorem push_ok (hz : Stage.Alphabet g c z) (ht : height g t ≤ c) (i : Fin k) (r : Fin m) :
    Cost g (push (d := d) i r) (Y.pack z T.parent,t)
      ((Y.push i r t).pack z T.parent) (pushW m k) (pushH k j) := by
  obtain ⟨e,f,_,q⟩ := hy.sizes
  have hl : c ≤ Book.factorH j := by omega
  have hm : Book.factorH j ≤ pushH k j := Book.appendH_ge _ _
  have hp := Peek.fst (A := Storage d m k) (B := Scalar) g (Y.pack z T.parent) t
  have hv := Cost.snd (A := Storage d m k) (B := Scalar) (g := g) (h := c)
    (y := t) (Y.pack z T.parent) ht
  obtain ⟨hu,hw⟩ := coord_low hy
  have hu' := hp.right.left.cost (h := Book.factorH j) ⟨hu,hy.lowD⟩
  have hw' := hp.right.right.cost (h := Book.factorH j) ⟨hw,hy.lowE⟩
  obtain ⟨hd,he⟩ := hy.diffs ht r
  have hd' := (hu'.pair hv).seq (single_ok hu hy.lowD (ht.trans hl) hd i)
  have he' := (hw'.pair hv).seq (single_ok hw hy.lowE (ht.trans hl) he i)
  exact ((hp.left.cost (config_low hz T.parent)).pair (hd'.pair he')).weaken
    (by unfold pushW; omega) (by omega)

include hy in
theorem refresh_ok (hz : Stage.Alphabet g c z) (hf : MM.Valid F w H)
    (hi : m*2+1 ≤ N) (hk : k*2 ≤ N) :
    Cost g (refresh (d := d) F) (Y.pack z T.parent)
      (Y.reset.pack z T.parent) (refreshW m k w) (refreshH N H j) := by
  obtain ⟨e,f,_,q⟩ := hy.sizes
  have hm : Book.factorH j ≤ refreshH N H j := by unfold refreshH Book.denseH; omega
  have hp := Peek.snd (A := Config d m) (B := Both (Side m k) (Side m k)) g
    (config z T.parent) (Y.pack z T.parent).2
  have hh := Cost.fst (D := Both (Side m k) (Side m k))
    (config_low hz T.parent) (Y.pack z T.parent).2
  obtain ⟨hu,hw⟩ := coord_low hy
  have hd := (hp.left.right.cost hy.lowD).seq (Book.rebuild_ok hy.lowD hf hi hk)
  have he := (hp.right.right.cost hy.lowE).seq (Book.rebuild_ok hy.lowE hf hi hk)
  have hx := (hp.left.left.cost (h := Book.factorH j) hu).pair hd
  have hy' := (hp.right.left.cost (h := Book.factorH j) hw).pair he
  exact (hh.pair (hx.pair hy')).weaken (by unfold refreshW; omega)
    (by unfold refreshH at *; omega)

end Rank2.Internal.Bridge.Storage
