import Rank2.Internal.Alter

/-! Assembling the constant-size input of each univariate probe.
Only the two diagonals and the requested normalized entries are read. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Radar
open Transfer Pencil

variable {m w h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {A C : Mid m K} {u c : Fin m → K}
    {k r : Fin m} {T : Ticket m} {f : Parents m}

structure Desk (D : Wire) (m : ℕ) where
  A : Reader D m
  C : Reader D m
  k : SiteAddr D m
  r : SiteAddr D m
  u : Code D (Point m)
  c : Code D (Point m)

structure Ready (g : Gauge K) (J : Desk D m) (X : D K) (A C : Mid m K)
    (k r : Fin m) (u c : Fin m → K) (w h : ℕ) : Prop where
  a : Reads g J.A X (block A) w h
  raw : Reads g J.C X (block C) w h
  root : At g J.k X k
  pivot : At g J.r X r
  old : Cost g J.u X u 0 h
  coeff : Cost g J.c X c 0 h

abbrev Pair := Both Scalar Scalar

def guide : Code (Both Scalar Pack) Pair :=
  let e := Frag.times Boxes.NE Boxes.NW
  .pair (.mul (.seq .snd (e 0 0)) .fst) (.mul .fst (.seq .snd (Boxes.SW 0 0)))

theorem guide_eq (A : Mid m K) (k r : Fin m) (c : K) :
    val guide (c,Boxes.row (block A) r k r r) = (gain A k r*c,c*bias A r) := by
  simp only [guide,val_pair,val_mul,val_seq,val_snd,val_fst]
  rw [← Frag.ev_apply,Frag.ev_times]
  rfl

def rawInput (J : Desk D m) : Code D Raw :=
  .pair (J.u.read J.r) (.pair (J.c.read J.r) (.pair (J.A J.r J.r) (J.C J.r J.r)))

def input (J : Desk D m) (θ : Fin 5 → SiteAddr D m) : Code D Flash.Data :=
  let R := Reads.normalize J.A J.k
  let b := Reads.pack J.A J.r J.k J.r J.r
  .pair (.pair (J.u.read J.r) (.seq (.pair (J.c.read J.r) b) guide))
    (.matrix (fun i j : Line 5 => .get (R (θ i.1) (θ j.1)) i.2 j.2))

def rawW (w : ℕ) := 17+(17+(w+w))
def bodyW (w : ℕ) := Code.matCost 10 10 (Reads.normW w+4)
def inpW (w : ℕ) := 17+(17+(w+w+(w+w))+cap guide)+bodyW w
def inpH (h : ℕ) := max (max h (cap guide*(h+1))) (Reads.normH h)

namespace Ready

variable {J : Desk D m} (j : Ready g J X A C k r u c w h)
include j

theorem raw_ok :
    Cost g (rawInput J) X (read A C r (u r) (c r)) (rawW w) h :=
  ((j.old.read j.pivot).pair ((j.coeff.read j.pivot).pair
    ((j.a j.pivot j.pivot).pair (j.raw j.pivot j.pivot)))).weaken le_rfl (by simp)

theorem input_ok {θ : Fin 5 → SiteAddr D m} {σ : Fin 5 → Fin m}
    (hs : Addresses g θ X σ) (he : σ 0 = r) :
    Cost g (input J θ) X (chart A k σ (u r) (c r)) (inpW w) (inpH h) := by
  subst r
  have ha := Reads.pack_ok j.a j.pivot j.root j.pivot j.pivot
  have hh := (((j.coeff.read j.pivot).pair ha).weaken le_rfl
    (show max (max h (0:ℕ)) h ≤ h by simp)).fixed guide
  rw [guide_eq] at hh
  have hf : Reads g (Reads.normalize J.A J.k) X (face A k) (Reads.normW w) (Reads.normH h) := Reads.norm_ok j.a j.root
  have hm := Cost.matrix (M := expand (select5 (face A k) σ))
    (p := fun i j' : Line 5 => .get ((Reads.normalize J.A J.k) (θ i.1) (θ j'.1)) i.2 j'.2)
    (fun i j' => (hf (hs i.1) (hs j'.1)).cell i.2 j'.2)
  rw [Book.line_card] at hm
  exact (((j.old.read j.pivot).pair hh).pair hm).weaken le_rfl
    (by unfold inpH; omega)

end Ready

def pending (F : Fetch D m) (L : Code D (Layout m)) : Reader D m :=
  fun i j => .matrix (fun p q => F (Read.address L i p) (Read.address L j q))

theorem pending_ok {F : Fetch D m} {M : Surface m K} {L : Code D (Layout m)}
    (hf : ReadsAt g F X M w h) (hl : Cost g L X Surface.vector 0 0) :
    Reads g (pending F L) X (block M.mid) (Code.matCost 2 2 w) h := by
  intro i j a b ha hb
  have he := Cost.matrix (M := block M.mid i j)
    (p := fun p q => F (Read.address L a p) (Read.address L b q))
    (fun p q => hf _ _ _ _ (Read.address_ok hl ha p) (Read.address_ok hl hb q))
  rw [Fintype.card_fin] at he; exact he

end Rank2.Internal.Star.Radar
