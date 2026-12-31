import Rank2.Internal.Storage

/-! Reporting the three positions where a compressed calculation
must fail, along with the full lower surface at its old center. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Surface Transfer Pencil
open Forest (Tree)

abbrev SiteIndex (m : ℕ) := Addr (Fin m)
abbrev Slots (m : ℕ) := Both (SiteIndex m) (Both (SiteIndex m) (SiteIndex m))
abbrev Clue (d m : ℕ) :=
  Both (Config d m) (Both (Point m) (Both (Face m) (Slots m)))

variable {m d k : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {h c j N w H l L : ℕ} {z : Fin d → K}
    {a : Left m K} {B S W : Mid m K} {b : Right m K}
    {T : Tree (Support.all m)} {Y : Twin m k K} {r : Fin m} {t : K}
    {A : Wire} {x : A K} {F : Book.Rebuild m k}

def Found (g : Gauge K) (c : ℕ) (z : Fin d → K) (T : Tree (Support.all m))
    (B : Mid m K) (b : Right m K) (y : Clue d m K) : Prop :=
  ∃ (u : Fin m → K) (S : Mid m K) (M : Surface m K) (r i l : Fin m),
    y = (config z T.parent,u,M,r,i,l) ∧
    Stage.Bounded g (c+2) u ∧ Resolves B (scales u) S ∧
    M.mid = advance B S ∧ M.rhs = moveR B S b ∧ Safe T M.mid M.rhs ∧
    ¬ Vanishes (T.predicted M.mid M.rhs) M.mid M.rhs (trio r i l) 0

def Reports (g : Gauge K) (c : ℕ) (z : Fin d → K) (T : Tree (Support.all m))
    (B : Mid m K) (b : Right m K) (P : Code A (Clue d m)) (x : A K) (w h : ℕ) : Prop :=
  ∃ y, Cost g P x y w h ∧ Found g c z T B b y

theorem Reports.weaken {P : Code A (Clue d m)}
    (hp : Reports g c z T B b P x w h) (hw : w ≤ l) (hh : h ≤ L) :
    Reports g c z T B b P x l L := by
  obtain ⟨y,hy,he⟩ := hp
  exact ⟨y,hy.weaken hw hh,he⟩

theorem Reports.bind {D : Wire} {P : Code A D} {Q : Code D (Clue d m)} {y : D K}
    (hp : Cost g P x y w h) (hq : Reports g c z T B b Q y l L) :
    Reports g c z T B b (P.seq Q) x (w+l) (max h L) := by
  obtain ⟨e,he,hf⟩ := hq
  exact ⟨e,hp.seq he,hf⟩

namespace Storage

abbrev Trial (d m k : ℕ) := Both (Storage d m k) Scalar
abbrev Marked (d m k : ℕ) := Both (Trial d m k) (View.Found m)

def report (F : Book.Rebuild m k) (r : Fin m) : Code (Marked d m k) (Clue d m) :=
  let P := (Code.fst.seq .fst : Code (Marked d m k) (Storage d m k))
  let I := (Code.snd.seq .snd : Code (Marked d m k) (SiteIndex m))
  let D := (P.seq .snd).seq .fst
  let L := P.seq .fst
  .pair L (.pair (D.seq .fst) (.pair ((D.seq .snd).seq (Book.dense F))
    (.pair (.addr r) (.pair (.read ((L.seq .snd).seq .fst) I) I))))

def reportW (m k w : ℕ) := Book.denseW m k w + 2

theorem report_ok (hy : Y.Holds g c h j T a B b S W)
    (hz : Stage.Alphabet g c z) (hf : MM.Valid F w H) (hi : m*2+1 ≤ N) (hk : k*2 ≤ N)
    (hp : Protected T.parent r Y.D.flat Y.E.flat Y.u Y.v t)
    (i : Fin m) (he : ¬ EdgePass Y.D.flat T.parent r (t-Y.u r) i) :
    Reports g c z T B b (report F r) ((Y.pack z T.parent,t),true,i)
      (reportW m k w) (refreshH N H j) := by
  obtain ⟨e,f,_,q⟩ := hy.sizes
  have hm : Book.factorH j ≤ refreshH N H j := by unfold refreshH Book.denseH; omega
  let X : Marked d m k K := ((Y.pack z T.parent,t),true,i)
  have hd := (Peek.fst (A := Trial d m k) (B := View.Found m) g X.1 X.2).left
  have hs := (Peek.snd (A := Trial d m k) (B := View.Found m) g X.1 X.2).right
  have hL := hd.left.cost (config_low hz T.parent)
  have hu := hd.right.left.left.cost (h := c+2) hy.lowU
  have hD := (hd.right.left.right.cost hy.lowD).seq (Book.dense_ok hy.lowD hf hi hk)
  have hI := hs.cost (h := 0) trivial
  have hp' := (hd.left.right.left.cost (h := 0) (fun _ => trivial)).read hI
  have hr := (Cost.addr (A := Marked d m k) g X r).pair (hp'.pair hI)
  have ht := hL.pair (hu.pair (hD.pair hr))
  refine ⟨_,ht.weaken (by unfold reportW; omega) (by unfold refreshH at *; omega),
    Y.u,S,Y.D.flat,r,T.parent i,i,rfl,hy.lowU,hy.duel.regular,?_,?_,?_,hy.exposed hp i he⟩
  · rw [hy.lower]; rfl
  · rw [hy.lower]; rfl
  · rw [hy.lower]; exact hy.duel.lower.safe

end Storage
end Rank2.Internal.Bridge
