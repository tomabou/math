import FastLDMI.Forest.Join

/-!
# Forming a positive branch from the output of the static scan

Every unit-vector test in the new block can be replaced by a test on
a legal selection of physical leaves with exactly the required cost.
-/
open Matrix Finset
open scoped Matrix
namespace FastLDMI.Polar.Table
open Bundle
noncomputable section
variable {V I K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {g : V → I} {T : Tables g K} {a : Heads g} {B : Matrix V V K} {l : ℤ} {h : V} {f : V → K}

def node (g : V → I) (T : Tables g K) (B : Matrix V V K) (h : V) (f : V → K) :=
  (join g T).act (fuse h f B)

structure Formation (g : V → I) (T : Tables g K) (a : Heads g)
    (B : Matrix V V K) (h : V) (f : V → K) : Prop where
  child : ∀ i, (T i).Good (a i)
  alt : LDMI.Alt B
  price : Respects (-(join g T).q) (join g T).q B
  allowed : Ready (join g T).q h f
  spans : Power (Port.hub a) (tight (join g T).q B) h (exactRow (join g T).q h f)

namespace Formation
variable (e : Formation g T a B h f)
include e

theorem ordinary : (node g T B h f).Ordinary :=
  (ordinary_join (fun i => (e.child i).toOrdinary)).act
    (fuse_count e.allowed.unit e.alt) (fuse_price e.allowed e.alt e.price)

theorem tests (r : V → K) (n : r ≠ 0) : ∃ R, (node g T B h f).offers R ∧ Tests R h r := by
  let q := (join g T).q
  have full := fun i => (e.child i).full
  have b := tight_alt e.alt q
  have u := e.allowed.exact.unit
  have y : Port.RealTest (fun i => (T i).offers) (tight q B) h (exactRow q h f) r := by
    by_cases d : r h = 0
    · exact (Port.arm_iff full b u n d).mpr (e.spans r n d)
    exact Port.hub_iff full b u d
  obtain ⟨P,t,x⟩ := y
  obtain ⟨J,j,w⟩ := offers_join (fun i => (e.child i).toSafe) t
  have z := w.act (fuse_price e.allowed e.alt e.price)
  rw [fuse_lead e.allowed e.alt e.price] at z
  exact ⟨_,⟨J,j,z⟩,x⟩

theorem good (p : 0 < l) : ((node g T B h f).rise h l).Good h :=
  e.ordinary.create p e.tests

end Formation

theorem scanned {W : Type} [Fintype W] [DecidableEq W]
    {D : Scan.Data W K} {s : Scan.State W K} {i : W} {q : W → ℤ} {c : ℤ}
    (u : Scan.Proper D) (x : s.Closed u.model) (w : Scan.Priced D q c)
    (grade : s.Graded q c) (full : s.mode i = .full) (p : s.tag i = i)
    {g : Part s.tag i → I} {T : Tables g K} {a : Heads g}
    (m : ∀ j, (Port.hub a j).val = D.hub j.val)
    (children : ∀ j, (T j).Good (a j))
    (prices : (join g T).q = atV s.tag i q)
    (B : Matrix (Part s.tag i) (Part s.tag i) K) (b : LDMI.Alt B)
    (price : Respects (-atV s.tag i q) (atV s.tag i q) B)
    (matchB : tight (atV s.tag i q) B = D.B.submatrix Subtype.val Subtype.val) :
    Formation g T a B (⟨i,p⟩ : Part s.tag i) (atV s.tag i (s.label D)) := by
  obtain ⟨k,e⟩ := x.ready_price u w grade full p
  refine ⟨children,b,by rw [prices]; exact price,by rw [prices]; exact k,?_⟩
  rw [prices,e,matchB]
  exact x.power u full p _ m

end
end FastLDMI.Polar.Table
