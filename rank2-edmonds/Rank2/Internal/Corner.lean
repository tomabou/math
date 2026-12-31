import Rank2.Internal.Best

/-! Retrieve the other three sites of the rectangle. The middle
search uses a pair scan; only the selected pair scans a third row. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Panel
open Cut Frag

variable {m d w h b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {W : Cells m K} {V : Set (Fin m)} {z : Fin d → K}
    {P : Code D (Data d m)} {i j a v : Fin m} {u : Bool}
    {r : SiteAddr D m}

def Located (W : Cells m K) (V : Set (Fin m)) (s : Slots m) :=
  Four W V (s 0) (s 1) (s 2) (s 3)

def Mark (W : Cells m K) (V : Set (Fin m)) (v a : Fin m) (p : Fin m × Fin m) :=
  p.1 ∈ side W V v false ∧ p.2 ∈ side W V v true ∧
    ¬ Color W true a p.1 ∧ Color W true p.2 p.1

def Last (W : Cells m K) (V : Set (Fin m)) (v a y x : Fin m) :=
  x ∈ side W V v false ∧ ¬Color W true y x ∧ Color W true a x

def mark (P : Code D (Data d m)) (r : SiteAddr D m) (p : Fin m × Fin m) :=
  both (member P false p.1) (both (member P true p.2)
    (both (opposite (cell P r p.1)) (color P true p.2 p.1)))

def last (P : Code D (Data d m)) (r : SiteAddr D m) (y x : Fin m) :=
  both (member P false x) (both (opposite (color P true y x)) (cell P r x))

theorem View.mark_ok (hv : View g b h P X z V v W) (hr : At g r X a) (p : Fin m × Fin m) :
    Tests g (mark P r p) X (Mark W V v a p) time (peak h) :=
  ((hv.member_ok false _).both ((hv.member_ok true _).both
    ((hv.cell_ok hr _).opposite.both (hv.color_ok true _ _)))).weaken
    (by unfold time; omega) (by unfold peak; omega)

theorem View.last_ok (hv : View g b h P X z V v W) (hr : At g r X a) (y x : Fin m) :
    Tests g (last P r y x) X (Last W V v a y x) time (peak h) :=
  ((hv.member_ok false x).both
    ((hv.color_ok true y x).opposite.both (hv.cell_ok hr x))).weaken
    (by unfold time; omega) (by unfold peak; omega)

def record (a b c d : SiteAddr D m) : Code D (Board.Spots m) :=
  .tab ![a,b,c,d]

theorem record_ok {a b c d : SiteAddr D m} {x y : Fin m}
    (ha : At g a X i) (hb : At g b X j) (hc : At g c X x) (hd : At g d X y) :
    Cost g (record a b c d) X ![i,j,x,y] 72 0 := by
  have h := Cost.table (I := Fin 4) (B := AddrV m)
    (p := ![a,b,c,d]) (v := ![i,j,x,y]) (Plan.addr4 ha hb hc hd)
  rw [Fintype.card_fin] at h
  exact h

def final (P : Code D (Data d m)) (r : SiteAddr D m) (p : Fin m × Fin m) :=
  seek (last P r p.2) (fun x => record (.addr p.1) (.addr p.2) r (.addr x))
    (record r r r r)

def corners (P : Code D (Data d m)) (r : SiteAddr D m) :=
  seek (mark P r) (final P r) (record r r r r)

def finalW (m : ℕ) := m*(time+1)+72
def cornerW (m : ℕ) := (m*m)*(time+1)+finalW m

namespace View

variable (hv : View g b h P X z V v W) (hr : At g r X a)
    (ha : Anchor W V v) (hp : Plain W V v) (hm : MaxRow W V v a)
include hv hr ha hp hm

theorem final_ok {p : Fin m × Fin m} (he : Mark W V v a p) :
    Yields g (final P r p) X (Located W V) (finalW m) (peak h) := by
  obtain ⟨hd,hb,hd',hb'⟩ := he
  have hh := Yields.seek (R := Located W V)
    (q := fun x => record (.addr p.1) (.addr p.2) r (.addr x)) (r := record r r r r)
    (w' := 72) (hv.last_ok hr p.2)
    (fun x hx => ⟨_,(record_ok (at_const ..) (at_const ..) hr (at_const ..)).weaken
      le_rfl (Nat.zero_le _),
      hp.rectangle ha hm.1 hb hd hx.1 hd' hb' hx.2.1 hx.2.2⟩)
    (fun hn => by
      obtain ⟨x,hx⟩ := hm.diff hb hd hd' hb'
      exact (hn x hx).elim)
  rw [Fintype.card_fin] at hh; exact hh

theorem corners_ok :
    Yields g (corners P r) X (Located W V) (cornerW m) (peak h) := by
  have hh := Yields.seek (R := Located W V) (q := final P r) (r := record r r r r)
    (hv.mark_ok hr) (fun _ he => hv.final_ok hr ha hp hm he)
    (fun hn => by
      obtain ⟨x,hx,hx'⟩ := hp.missing ha hm.1
      obtain ⟨y,hy,hy'⟩ := hp.present ha hx
      exact (hn (x,y) ⟨hx,hy,hx',hy'⟩).elim)
  rw [Fintype.card_prod,Fintype.card_fin] at hh; exact hh

end View

def rectangle (d : ℕ) (o : Fin m) : Code (Data d m) (Board.Spots m) :=
  .keep (maximal d o) (corners .fst .snd)

theorem rectangle_ok (hv : View g b h .arg (data z V v W) z V v W)
    (ha : Anchor W V v) (hp : Plain W V v) (o : Fin m) :
    Yields g (rectangle d o) (data z V v W) (Located W V)
      (bestW m m + cornerW m) (peak h) := by
  obtain ⟨a,hc,hm⟩ := maximal_ok hv ha o
  have hg : View g b h (Code.fst : Code (Both (Data d m) (AddrV m)) _)
      (data z V v W,a) z V v W := ⟨Peek.fst ..,hv.alphabet,hv.low⟩
  have ht := (Peek.snd (A := Data d m) (B := AddrV m) g (data z V v W) a).cost
    (h := 0) trivial
  exact (Yields.keep hc (hg.corners_ok (ht.weaken (by decide) le_rfl) ha hp hm)).weaken
    le_rfl (by simp)

end Rank2.Internal.Star.Panel
