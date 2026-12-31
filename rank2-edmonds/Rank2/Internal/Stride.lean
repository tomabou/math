import Rank2.Internal.Reader

/-! One linear scan for a useful arc. It returns a direction and
both endpoints, so the continuation need not repeat the search. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Stride
open Cut Frag

abbrev Result (m : ℕ) := Both Flag (Both (AddrV m) (AddrV m))

variable {m n w h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A : Wire} {X : A K} {W : Cells m K} {R : Reader A m}
    {i j t p q l : Fin m} {u : Bool} {S V : Set (Fin m)} {a b f : Fin m → Fin m}
    {d e r s v : SiteAddr A m} {F B : Code A (Track m)}

def flag (R : Reader A m) (u : Bool) (d e v : SiteAddr A m) : Code A Flag :=
  either (Reads.check R (.inl u) d v d v)
    (either (Reads.check R (.inl u) e v e v)
      (opposite (Reads.check R (.inr 3) d v e v)))

def report (b : Bool) (d e : SiteAddr A m) : Code A (Result m) :=
  .pair (.flag b) (.pair d e)

def direct (R : Reader A m) (u : Bool) (d e v : SiteAddr A m) : Code A (Result m) :=
  .cond (Reads.check R (.inl u) d v d v) (report true d e)
    (.cond (Reads.check R (.inl u) e v e v) (report true e d) (report false d e))

def fee (w : ℕ) := Reads.time w
def time (n w : ℕ) := (n+1)*(3*fee w+7)+(2*fee w+35)

def claim (W : Cells m K) (u : Bool) (S : Set (Fin m)) (t : Fin m)
    (z : Result m K) := Proposal W u S t z.1 z.2.1 z.2.2

theorem flag_ok (hr : Reads g R X W w h) (hd : At g d X i) (he : At g e X j)
    (hv : At g v X t) (u : Bool) :
    Tests g (flag R u d e v) X (Entry W u i j t) (3*fee w+6) (Reads.high h) :=
  ((hr.color hd hv u).either ((hr.color he hv u).either
    (hr.twins hd he hv).opposite)).weaken (by unfold fee; omega) (by simp)

theorem report_ok (hd : At g d X i) (he : At g e X j) (b : Bool) :
    Cost g (report b d e) X (b,i,j) 33 0 :=
  (Cost.flag g X b).pair (Cost.pair hd he)

theorem direct_ok (hr : Reads g R X W w h) (hd : At g d X i) (he : At g e X j)
    (hv : At g v X t) (hi : i ∈ S) (hj : j ∈ S)
    (hc : Color W u i j) (ht : Entry W u i j t) :
    Yields g (direct R u d e v) X (claim W u S t) (2*fee w+35) (Reads.high h) := by
  obtain ⟨ha,hb,hf⟩ := ht.proposal hi hj hc
  rw [direct]
  let H := Reads.high h
  have h₁ := hr.color hd hv u
  have h₂ := hr.color he hv u
  have hp : ∀ hi : ¬ Color W u i t, Yields g
      (.cond (Reads.check R (.inl u) e v e v) (report true e d) (report false d e)) X
      (claim W u S t) (fee w+(1+33)) H := by
    intro hn
    exact (Yields.cond (w' := 33) (h' := 0) h₂
      (fun hh => ⟨_,report_ok he hd true,hb hh⟩)
      (fun hh => ⟨_,report_ok hd he false,hf hn hh⟩)).weaken le_rfl (by simp [H])
  exact (Yields.cond h₁ (fun hh =>
    ⟨_,(report_ok hd he true).weaken (by omega : 33 ≤ fee w+(1+33)) (Nat.zero_le H),ha hh⟩)
      hp).weaken (by unfold fee; omega) (by simp [H])

def endAt (r : SiteAddr A m) (F : Code A (Track m)) (hn : n ≤ m) : Arc n → SiteAddr A m
  | none => r
  | some i => F.atIdx (Fin.castLE hn i)

theorem endAt_ok (hr : At g r X p) (hf : Cost g F X f 14 0)
    (hn : n ≤ m) (i : Arc n) : At g (endAt r F hn i) X (start p f hn i) := by
  cases i
  · exact hr
  · exact hf.get _

theorem stop_ok (hs : At g s X q) (hb : Cost g B X b 14 0)
    (hn : n ≤ m) (i : Arc n) : At g (endAt s B hn i) X (stop q b hn i) := by
  cases i
  · exact hs
  · exact hb.get _

def choose (R : Reader A m) (u : Bool) (r s : SiteAddr A m) (B F : Code A (Track m))
    (l : Fin m) : Code A (Result m) :=
  let a := endAt r F l.isLt.le
  let b := endAt s B l.isLt.le
  let v := B.atIdx l
  seek (fun i => flag R u (a i) (b i) v)
    (fun i => direct R u (a i) (b i) v) (report false r s)

theorem choose_ok (hr : Reads g R X W w h) (hp : At g r X p) (hq : At g s X q)
    (hb : Cost g B X b 14 0) (hf : Cost g F X f 14 0)
    (hc : Climb W u p q b f l.val) (ht : Tour (points W p) (V \ {p}) q a b) :
    Yields g (choose R u r s B F l) X (claim W u (terrain p q b l.val) (b l))
      (time l.val w) (Reads.high h) := by
  let a := endAt r F l.isLt.le
  let d := endAt s B l.isLt.le
  have hv : At g (B.atIdx l) X (b l) := hb.get l
  have he := Yields.seek (R := claim W u (terrain p q b l.val) (b l))
    (q := fun i => direct R u (a i) (d i) (B.atIdx l)) (r := report false r s)
    (w' := 2*fee w+35)
    (fun i => flag_ok hr (endAt_ok hp hf l.isLt.le i) (stop_ok hq hb l.isLt.le i) hv u)
    (fun i hi => by
      obtain ⟨hx,hy,hz⟩ := hc.arc l.isLt.le i
      exact direct_ok hr (endAt_ok hp hf l.isLt.le i) (stop_ok hq hb l.isLt.le i) hv hx hy hz hi)
    (fun hh => by obtain ⟨i,hi⟩ := hc.pick ht; exact (hh i hi).elim)
  rw [Fintype.card_option,Fintype.card_fin] at he
  exact he

end Rank2.Internal.Star.Stride
